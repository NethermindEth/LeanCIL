using System.Runtime.CompilerServices;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// CIL.Extraction.interpolationFold independently checks the same handler calls and stack effects.
internal static class Interpolations
{
    const string Handler = "System.Runtime.CompilerServices.DefaultInterpolatedStringHandler";

    // Interior includes the live formatted loads. Folded contains only the instructions replaced by the fold.
    internal sealed record Analysis(
        HashSet<Instruction> Folded, HashSet<Instruction> Consumed, HashSet<Instruction> Results,
        HashSet<Instruction> Interior);

    static readonly ConditionalWeakTable<MethodDefinition, Analysis> cache = new();

    internal static Analysis Analyze(MethodDefinition method) => cache.GetValue(method, Compute);

    internal static bool IsHandler(TypeReference type) => Runtime(type, Handler);

    internal static InvalidDataException LocalRefusal(Instruction site) => new($"""
        Unsupported use of an interpolated string handler: {site}
          Only the default handler pattern with plain integer or char holes may use this local.
        """.ReplaceLineEndings("\n"));

    static int? AddressedLocal(Instruction instruction) =>
        instruction is { OpCode.Code: Code.Ldloca or Code.Ldloca_S, Operand: VariableDefinition local } &&
            IsHandler(local.VariableType) ? local.Index : null;

    static int? Int32Constant(Instruction instruction) => instruction.OpCode.Code switch
    {
        Code.Ldc_I4_M1 => -1,
        Code.Ldc_I4_0 => 0,
        Code.Ldc_I4_1 => 1,
        Code.Ldc_I4_2 => 2,
        Code.Ldc_I4_3 => 3,
        Code.Ldc_I4_4 => 4,
        Code.Ldc_I4_5 => 5,
        Code.Ldc_I4_6 => 6,
        Code.Ldc_I4_7 => 7,
        Code.Ldc_I4_8 => 8,
        Code.Ldc_I4_S => (sbyte)instruction.Operand,
        Code.Ldc_I4 => (int)instruction.Operand,
        _ => null
    };

    static bool FormattedOperand(int handler, Instruction instruction) =>
        Int32Constant(instruction) is not null || instruction.OpCode.Code switch
        {
            Code.Ldc_I8 or Code.Ldarg_0 or Code.Ldarg_1 or Code.Ldarg_2 or Code.Ldarg_3 or Code.Ldarg_S or
                Code.Ldarg => true,
            Code.Ldloc_0 or Code.Ldloc_1 or Code.Ldloc_2 or Code.Ldloc_3 or Code.Ldloc_S or Code.Ldloc =>
                FeatureConstants.Local(instruction) != handler,
            _ => false
        };

    static bool Runtime(TypeReference type, string name) =>
        type is not TypeSpecification && type.FullName == name && LayoutEvidence.Scope(type) == TypeTests.RuntimeScope;

    static bool HandlerCall(Instruction instruction, string name, string[] parameters, string result) =>
        instruction.OpCode.Code == Code.Call && instruction.Operand is MethodReference method &&
        method is not GenericInstanceMethod && !method.HasGenericParameters && IsHandler(method.DeclaringType) &&
        method.Name == name && method.HasThis && !method.ExplicitThis &&
        method.CallingConvention == MethodCallingConvention.Default &&
        method.Parameters.Select(parameter => parameter.ParameterType).Zip(parameters)
            .All(pair => Runtime(pair.First, pair.Second)) && method.Parameters.Count == parameters.Length &&
        (result == "System.Void"
            ? method.ReturnType.MetadataType == MetadataType.Void : Runtime(method.ReturnType, result));

    static bool FormattedCall(Instruction instruction) =>
        instruction.OpCode.Code == Code.Call && instruction.Operand is GenericInstanceMethod
        {
            ElementMethod: { Name: "AppendFormatted", HasThis: true, ExplicitThis: false } element,
            GenericArguments: [var argument]
        } && IsHandler(element.DeclaringType) && element.CallingConvention == MethodCallingConvention.Generic &&
        element.GenericParameters.Count == 1 && element.ReturnType.FullName == "System.Void" &&
        element.Parameters is
            [{ ParameterType: GenericParameter { Type: GenericParameterType.Method, Position: 0 } }] &&
        argument is not TypeSpecification && argument.MetadataType is MetadataType.SByte or MetadataType.Byte or
            MetadataType.Int16 or MetadataType.UInt16 or MetadataType.Int32 or MetadataType.UInt32 or
            MetadataType.Int64 or MetadataType.UInt64 or MetadataType.Char;

    enum Role { Handler, Value, Consumed, Result }

    // A formatted value stays on the stack until the next handler address pops it.
    static List<Role>? Segments(IList<Instruction> code, int at, int handler, ref long literalLength, ref int holes)
    {
        List<Role> roles = [];
        var pending = false;
        while (at + 1 < code.Count && AddressedLocal(code[at]) == handler)
        {
            roles.Add(pending ? Role.Consumed : Role.Handler);
            var load = code[at + 1];
            if (HandlerCall(load, "ToStringAndClear", [], "System.String"))
            {
                roles.Add(Role.Result);
                return roles;
            }
            if (at + 2 >= code.Count)
            {
                return null;
            }
            var call = code[at + 2];
            if (load.OpCode.Code == Code.Ldstr && HandlerCall(call, "AppendLiteral", ["System.String"], "System.Void"))
            {
                pending = false;
                literalLength += ((string)load.Operand).Length;
            }
            else if (FormattedOperand(handler, load) && FormattedCall(call))
            {
                pending = true;
                holes++;
            }
            else
            {
                return null;
            }
            roles.AddRange([pending ? Role.Value : Role.Handler, Role.Handler]);
            at += 3;
        }
        return null;
    }

    // The constructor sizes a rented buffer from both counts. Forged counts could exceed the array limit.
    static List<Role>? Fold(IList<Instruction> code, int at)
    {
        if (at + 4 > code.Count || AddressedLocal(code[at]) is not int handler ||
            Int32Constant(code[at + 1]) is not int statedLength ||
            Int32Constant(code[at + 2]) is not int statedHoles ||
            !HandlerCall(code[at + 3], ".ctor", ["System.Int32", "System.Int32"], "System.Void"))
        {
            return null;
        }
        var literalLength = 0L;
        var holes = 0;
        return Segments(code, at + 4, handler, ref literalLength, ref holes) is { } roles && holes > 0 &&
            literalLength == statedLength && holes == statedHoles && InterpolationSize.Fits(literalLength, holes)
            ? [Role.Handler, Role.Handler, Role.Handler, Role.Handler, .. roles] : null;
    }

    static Analysis Compute(MethodDefinition method)
    {
        var code = method.Body.Instructions;
        var analysis = new Analysis([], [], [], []);
        for (var at = 0; at < code.Count; at++)
        {
            if (Fold(code, at) is not { } roles)
            {
                continue;
            }
            for (var index = 0; index < roles.Count; index++)
            {
                var instruction = code[at + index];
                if (index > 0)
                {
                    analysis.Interior.Add(instruction);
                }
                if (roles[index] == Role.Value)
                {
                    continue;
                }
                analysis.Folded.Add(instruction);
                if (roles[index] == Role.Consumed)
                {
                    analysis.Consumed.Add(instruction);
                }
                if (roles[index] == Role.Result)
                {
                    analysis.Results.Add(instruction);
                }
            }
            at += roles.Count - 1;
        }
        return analysis;
    }
}
