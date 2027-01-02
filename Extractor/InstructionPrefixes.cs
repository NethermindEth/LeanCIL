using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

/// <summary>The ECMA-335 instruction prefixes, each of which modifies the instruction after it.</summary>
internal static class InstructionPrefixes
{
    internal static bool IsPrefix(Code code) =>
        code is Code.Unaligned or Code.Volatile or Code.Tail or Code.Constrained or Code.No or Code.Readonly;

    internal static bool IsStaticVirtualSlot(MethodDefinition? method) =>
        method is { IsStatic: true, IsVirtual: true, DeclaringType.IsInterface: true };

    internal static void ValidatePrefix(MethodDefinition method, Instruction instruction)
    {
        var next = instruction.Next;
        switch (instruction.OpCode.Code)
        {
            case Code.Unaligned:
                if (instruction.Operand is not byte alignment || alignment is not (1 or 2 or 4) ||
                    next is null || !MemoryPrefixes.SupportedTarget(next))
                    throw new InvalidDataException("Unsupported or malformed unaligned prefix");
                break;
            case Code.Volatile or Code.No:
                throw new InvalidDataException($"Unsupported instruction: {instruction}");
            case Code.Tail:
                var result = next switch
                {
                    { OpCode.Code: Code.Call, Operand: MethodReference direct } => CallReturnType.Resolve(direct),
                    { OpCode.Code: Code.Callvirt, Operand: MethodReference { HasThis: true } instance } =>
                        CallReturnType.Resolve(instance),
                    { OpCode.Code: Code.Calli, Operand: CallSite signature } => signature.ReturnType,
                    _ => null
                };
                var returns = next?.Next is { OpCode.Code: Code.Ret, Operand: null };
                if (instruction.Operand is not null || result is null || !returns)
                    throw new InvalidDataException("Unsupported tail prefix: requires an adjacent call and return");
                if (StructuralSignatures.Current.Type(MethodReturns.Runtime(result)) !=
                    StructuralSignatures.Current.Type(MethodReturns.Runtime(method.ReturnType)))
                    throw new InvalidDataException("Unsupported tail prefix: mismatched return type");
                break;
            case Code.Constrained:
                if (instruction.Operand is not TypeReference || next?.Operand is not MethodReference target ||
                    next.OpCode.Code is not (Code.Call or Code.Callvirt))
                    throw new InvalidDataException("Constrained prefix requires an adjacent constrained call");
                // An instance slot is called with callvirt and a static virtual slot with call.
                if (next.OpCode.Code != (target.HasThis ? Code.Callvirt : Code.Call) ||
                    !target.HasThis && !IsStaticVirtualSlot(target.Resolve()))
                    throw new InvalidDataException("Unsupported constrained method slot");
                break;
            case Code.Readonly:
                if (next is not null && ArrayAddress.Read(next) is not null)
                    throw new InvalidDataException(
                        "Unsupported reachable readonly. call to a rectangular array's Address");
                if (instruction.Operand is not null ||
                    next is not { OpCode.Code: Code.Ldelema, Operand: TypeReference })
                    throw new InvalidDataException("Readonly prefix requires an immediate array element address");
                break;
        }
    }

    // ECMA-335 III.2.5 and III.2.6 allow either order, but only volatile. can modify a static field.
    static bool MemoryAccess(Instruction? target) => target is not null &&
        (MemoryPrefixes.SupportedTarget(target) || target is
            { OpCode.Code: Code.Ldind_R4 or Code.Ldind_R8 or Code.Ldind_Ref or Code.Stind_R4 or Code.Stind_R8
                or Code.Stind_Ref, Operand: null });

    // ECMA-335 III.2.2 lets no. combine only checks applicable to the following opcode.
    const byte TypeCheck = 1, RangeCheck = 2, NullCheck = 4;

    static int SuppressibleChecks(Instruction? target) => target switch
    {
        { OpCode.Code: Code.Castclass or Code.Unbox, Operand: TypeReference } => TypeCheck,
        { OpCode.Code: Code.Ldelema or Code.Stelem_Any, Operand: TypeReference } => TypeCheck | RangeCheck | NullCheck,
        { OpCode.Code: Code.Stelem_Ref, Operand: null } => TypeCheck | RangeCheck | NullCheck,
        { OpCode.Code: Code.Ldelem_Any, Operand: TypeReference } => RangeCheck | NullCheck,
        { OpCode.Code: Code.Ldelem_I1 or Code.Ldelem_U1 or Code.Ldelem_I2 or Code.Ldelem_U2 or Code.Ldelem_I4
            or Code.Ldelem_U4 or Code.Ldelem_I8 or Code.Ldelem_I or Code.Ldelem_R4 or Code.Ldelem_R8 or Code.Ldelem_Ref
            or Code.Stelem_I or Code.Stelem_I1 or Code.Stelem_I2 or Code.Stelem_I4 or Code.Stelem_I8 or Code.Stelem_R4
            or Code.Stelem_R8, Operand: null } => RangeCheck | NullCheck,
        { OpCode.Code: Code.Ldfld or Code.Stfld, Operand: FieldReference } => NullCheck,
        { OpCode.Code: Code.Callvirt or Code.Ldvirtftn, Operand: MethodReference { HasThis: true } } => NullCheck,
        _ => 0
    };

    /// <summary>Legal sequences that can be represented only by holes in unreachable code.</summary>
    static bool ValidOutsideModel(Instruction prefix) => prefix.OpCode.Code switch
    {
        Code.Volatile when prefix.Operand is null => prefix.Next switch
        {
            { OpCode.Code: Code.Unaligned } alignment => MemoryAccess(alignment.Next),
            { OpCode.Code: Code.Ldsfld or Code.Stsfld, Operand: FieldReference } => true,
            var target => MemoryAccess(target)
        },
        Code.Unaligned when prefix.Operand is byte alignment && alignment is 1 or 2 or 4 =>
            prefix.Next is { OpCode.Code: Code.Volatile } modifier ? MemoryAccess(modifier.Next)
                : MemoryAccess(prefix.Next) && !MemoryPrefixes.SupportedTarget(prefix.Next),
        Code.No when prefix.Operand is byte flags && flags != 0 => (flags & ~SuppressibleChecks(prefix.Next)) == 0,
        Code.Readonly when prefix.Next is { } call => ArrayAddress.Read(call) is not null,
        _ => false
    };

    /// <summary>
    /// Checks prefix structure and branch entry in the entire body. Reachable sites also need model support.
    /// </summary>
    internal static void Validate(MethodDefinition method)
    {
        foreach (var instruction in method.Body.Instructions)
        {
            if (IsPrefix(instruction.OpCode.Code) && !ValidOutsideModel(instruction))
                ValidatePrefix(method, instruction);
            Instruction?[] targets = instruction.Operand switch
            {
                Instruction target => [target],
                Instruction[] arms => arms,
                _ => []
            };
            foreach (var target in targets)
                if (target?.Previous is { } prefix && IsPrefix(prefix.OpCode.Code))
                    throw new InvalidDataException($"""
                        Branch enters the instruction after a prefix
                          {instruction} enters {target}, which {prefix.OpCode.Name} modifies.
                        """);
        }
    }
}
