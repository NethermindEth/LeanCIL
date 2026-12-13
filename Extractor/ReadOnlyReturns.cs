using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// The model returns a `ref readonly` reference as a plain one, so the caller is held to what C# allows it: reading
// through the reference, offsetting it and passing it on as `in` or `ref readonly`. A store through it, an escape
// into memory or a writable return of it is refused.
internal static class ReadOnlyReturns
{
    const string IsReadOnly = "System.Runtime.CompilerServices.IsReadOnlyAttribute";
    const string RequiresLocation = "System.Runtime.CompilerServices.RequiresLocationAttribute";

    internal static void Validate(MethodDefinition method, IReadOnlySet<Instruction> reachable)
    {
        if (!method.HasBody || !method.Body.Instructions.Any(instruction =>
                instruction.Operand is MethodReference callee && Returns(callee)))
            return;
        // Locals and arguments are tracked flow-insensitively: once one holds a readonly reference it stays readonly.
        var locals = new bool[method.Body.Variables.Count];
        var arguments = new bool[method.Parameters.Count + (method.HasThis ? 1 : 0)];
        var incoming = new Dictionary<Instruction, bool[]>();
        var pending = new Queue<Instruction>();
        void Seed()
        {
            pending.Clear();
            incoming.Clear();
            incoming[method.Body.Instructions[0]] = [];
            pending.Enqueue(method.Body.Instructions[0]);
            foreach (var handler in method.Body.ExceptionHandlers)
            {
                incoming[handler.HandlerStart] = handler.HandlerType == ExceptionHandlerType.Catch ? [false] : [];
                pending.Enqueue(handler.HandlerStart);
            }
        }
        Seed();
        while (pending.TryDequeue(out var instruction))
        {
            if (!reachable.Contains(instruction) || !incoming.TryGetValue(instruction, out var before)) continue;
            var stack = before.ToList();
            bool Pop()
            {
                if (stack.Count == 0)
                    throw new InvalidDataException("Invalid evaluation stack during readonly reference analysis");
                var result = stack[^1];
                stack.RemoveAt(stack.Count - 1);
                return result;
            }
            bool Mark(bool[] slots, int index)
            {
                if (slots[index]) return false;
                slots[index] = true;
                return true;
            }

            var code = instruction.OpCode.Code;
            var grown = false;
            if (code is Code.Call or Code.Callvirt or Code.Newobj)
            {
                var callee = (MethodReference)instruction.Operand;
                var count = callee.Parameters.Count + (code != Code.Newobj && callee.HasThis ? 1 : 0);
                for (var index = count - 1; index >= 0; index--)
                    if (Pop()) Accepts(method, instruction, callee, index - (count - callee.Parameters.Count));
                if (code == Code.Newobj || MethodReturns.Runtime(callee.ReturnType).MetadataType != MetadataType.Void)
                    stack.Add(code != Code.Newobj && Returns(callee));
            }
            else if (code == Code.Calli)
            {
                var site = (Mono.Cecil.CallSite)instruction.Operand;
                for (var index = site.Parameters.Count + (site.HasThis ? 1 : 0); index >= 0; index--)
                    if (Pop()) throw Refused("passed through an indirect call", instruction);
                if (site.ReturnType.MetadataType != MetadataType.Void) stack.Add(false);
            }
            else if (code == Code.Ret)
            {
                if (stack.Count != 0 && Pop() && !Returns(method))
                    throw Refused("returned as a writable reference", instruction);
            }
            else if (code is Code.Leave or Code.Leave_S)
                stack.Clear();
            else if (code == Code.Dup)
            {
                var value = Pop();
                stack.Add(value);
                stack.Add(value);
            }
            else if (code is Code.Stloc or Code.Stloc_S or Code.Stloc_0 or Code.Stloc_1 or Code.Stloc_2 or Code.Stloc_3)
                grown = Pop() && Mark(locals, FeatureConstants.Local(instruction));
            else if (code is Code.Ldloc or Code.Ldloc_S or Code.Ldloc_0 or Code.Ldloc_1 or Code.Ldloc_2 or Code.Ldloc_3)
                stack.Add(locals[FeatureConstants.Local(instruction)]);
            else if (code is Code.Starg or Code.Starg_S)
                grown = Pop() &&
                    Mark(arguments, MethodArguments.Index(method, (ParameterDefinition)instruction.Operand));
            else if (MethodArguments.LoadIndex(method, instruction) is { } argument)
                stack.Add(arguments[argument]);
            else
            {
                var popped = new List<bool>();
                for (var index = Pops(instruction); index > 0; index--) popped.Add(Pop());
                if (Stores(code) && popped.Any(value => value))
                    throw Refused("stored through or into memory", instruction);
                if (Destination(code) is { } destination && popped[destination])
                    throw Refused("written through", instruction);
                if (Pushes(instruction))
                    stack.Add(Offsets(code) && popped.Any(value => value));
            }

            if (grown)
            {
                // A local or argument became readonly: every load of it must be revisited.
                Seed();
                continue;
            }
            void Successor(Instruction? target)
            {
                if (target is null || !reachable.Contains(target)) return;
                if (incoming.TryGetValue(target, out var previous))
                {
                    if (previous.Length != stack.Count)
                        throw new InvalidDataException($"Inconsistent evaluation stack at {target}");
                    var merged = previous.Zip(stack, (left, right) => left || right).ToArray();
                    if (merged.SequenceEqual(previous)) return;
                    incoming[target] = merged;
                }
                else incoming[target] = [.. stack];
                pending.Enqueue(target);
            }
            if (instruction.Operand is Instruction next) Successor(next);
            if (instruction.Operand is Instruction[] targets)
                foreach (var target in targets) Successor(target);
            if (instruction.OpCode.FlowControl is not (FlowControl.Return or FlowControl.Branch or FlowControl.Throw))
                Successor(instruction.Next);
        }
    }

    // Whether the method returns a closed `ref readonly` reference.
    static bool Returns(MethodReference method) => InReferences.ReadOnlyReturn(method.ReturnType) is not null;

    // A readonly reference may be passed as an `in` or `ref readonly` parameter, or as the receiver of a readonly
    // member, which C# permits without a defensive copy; the callee's own body or model is then checked.
    static void Accepts(MethodDefinition method, Instruction instruction, MethodReference callee, int parameter)
    {
        var definition = callee.Resolve();
        var accepted = definition is not null && (parameter < 0
            ? ReadOnlyMarked(definition) || ReadOnlyMarked(definition.DeclaringType)
            : ReadOnlyParameter(definition.Parameters[parameter]));
        if (!accepted)
            throw Refused($"passed to a writable {(parameter < 0 ? "receiver" : "parameter")} of " + callee.FullName,
                instruction);
    }

    // Attributes are matched by name: a core library callee carries its own definitions of them. A forged one only
    // admits a pass the model already runs as a plain reference.
    static bool ReadOnlyParameter(ParameterDefinition parameter) => InReferences.Is(parameter.ParameterType) ||
        parameter.IsIn && !parameter.IsOut && parameter.CustomAttributes.Any(attribute =>
            attribute.AttributeType.FullName is IsReadOnly or RequiresLocation);

    static bool ReadOnlyMarked(ICustomAttributeProvider provider) =>
        provider.CustomAttributes.Any(attribute => attribute.AttributeType.FullName == IsReadOnly);

    static InvalidDataException Refused(string use, Instruction instruction) =>
        new($"Unsupported write through a `ref readonly` return: the reference is {use}: {instruction}");

    // Instructions that write memory or a field; a readonly reference may be neither their target nor their value.
    static bool Stores(Code code) => code is Code.Stind_I or Code.Stind_I1 or Code.Stind_I2 or Code.Stind_I4 or
        Code.Stind_I8 or Code.Stind_R4 or Code.Stind_R8 or Code.Stind_Ref or Code.Stobj or Code.Stfld or Code.Stsfld or
        Code.Stelem_Any or Code.Stelem_I or Code.Stelem_I1 or Code.Stelem_I2 or Code.Stelem_I4 or Code.Stelem_I8 or
        Code.Stelem_R4 or Code.Stelem_R8 or Code.Stelem_Ref or Code.Initobj;

    // The popped operand, counted from the top of the stack, that block writes and copies write through.
    static int? Destination(Code code) => code switch
    {
        Code.Cpobj => 1,
        Code.Cpblk or Code.Initblk => 2,
        _ => null
    };

    // Results that address the operand's storage keep its restriction; any other result is a value read from it.
    static bool Offsets(Code code) => code is Code.Add or Code.Sub or Code.Add_Ovf or Code.Add_Ovf_Un or
        Code.Sub_Ovf or Code.Sub_Ovf_Un or Code.Ldflda or Code.Conv_I or Code.Conv_U or Code.Conv_Ovf_I or
        Code.Conv_Ovf_I_Un or Code.Conv_Ovf_U or Code.Conv_Ovf_U_Un or Code.Conv_I8 or Code.Conv_U8;

    static int Pops(Instruction instruction) => instruction.OpCode.StackBehaviourPop switch
    {
        StackBehaviour.Pop0 => 0,
        StackBehaviour.Pop1 or StackBehaviour.Popi or StackBehaviour.Popref => 1,
        StackBehaviour.Pop1_pop1 or StackBehaviour.Popi_pop1 or StackBehaviour.Popi_popi or
            StackBehaviour.Popi_popi8 or StackBehaviour.Popi_popr4 or StackBehaviour.Popi_popr8 or
            StackBehaviour.Popref_pop1 or StackBehaviour.Popref_popi => 2,
        StackBehaviour.Popi_popi_popi or StackBehaviour.Popref_popi_popi or StackBehaviour.Popref_popi_popi8 or
            StackBehaviour.Popref_popi_popr4 or StackBehaviour.Popref_popi_popr8 or
            StackBehaviour.Popref_popi_popref => 3,
        _ => throw new InvalidDataException($"Unsupported stack effect in readonly reference analysis: {instruction}")
    };

    static bool Pushes(Instruction instruction) => instruction.OpCode.StackBehaviourPush switch
    {
        StackBehaviour.Push0 => false,
        StackBehaviour.Push1 or StackBehaviour.Pushi or StackBehaviour.Pushi8 or StackBehaviour.Pushr4 or
            StackBehaviour.Pushr8 or StackBehaviour.Pushref => true,
        _ => throw new InvalidDataException($"Unsupported stack effect in readonly reference analysis: {instruction}")
    };
}
