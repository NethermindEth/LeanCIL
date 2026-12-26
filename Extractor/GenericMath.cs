using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

/// <summary>
/// The runtime's generic-math interfaces, as constraints that integer primitives satisfy.
/// A static member of <c>INumberBase&lt;P&gt;</c> called under <c>constrained. P</c> binds P's own member.
/// </summary>
internal static class GenericMath
{
    const string NumberBase = "System.Numerics.INumberBase`1";

    static readonly HashSet<string> Interfaces = new(StringComparer.Ordinal)
    {
        "System.Numerics.IBinaryInteger`1", NumberBase
    };

    /// <summary>Whether <paramref name="type"/> is an integer primitive, the only type that satisfies them.</summary>
    internal static bool Integer(TypeReference type) => type is not TypeSpecification &&
        type.MetadataType is MetadataType.Char or MetadataType.SByte or MetadataType.Byte or MetadataType.Int16 or
            MetadataType.UInt16 or MetadataType.Int32 or MetadataType.UInt32 or MetadataType.Int64 or
            MetadataType.UInt64 or MetadataType.IntPtr or MetadataType.UIntPtr;

    /// <summary>
    /// Whether <paramref name="constraint"/> is a supported interface closed over <paramref name="argument"/> itself.
    /// An example is <c>IBinaryInteger&lt;byte&gt;</c> for <c>byte</c>.
    /// </summary>
    internal static bool Satisfies(TypeReference constraint, TypeReference argument) =>
        Integer(argument) && constraint is GenericInstanceType { GenericArguments.Count: 1 } closed &&
        Interfaces.Contains(closed.ElementType.FullName) &&
        RuntimeModels.ExactScope(closed.ElementType, PlatformAssemblies.SystemRuntime) &&
        StructuralSignatures.Current.Type(closed.GenericArguments[0]) ==
            StructuralSignatures.Current.Type(argument);

    /// <summary>
    /// Whether <paramref name="call"/> calls <c>INumberBase&lt;P&gt;.CreateTruncating</c> under <c>constrained. P</c>.
    /// P and the source type are integer primitives. The slot has no managed body.
    /// CIL/Extraction/TruncatingConversions.lean models it as P's own conversion.
    /// </summary>
    internal static bool TruncatingCall(Instruction call)
    {
        if (call is not { OpCode.Code: Code.Call, Operand: GenericInstanceMethod { GenericArguments.Count: 1 } method,
                Previous: { OpCode.Code: Code.Constrained, Operand: TypeReference receiver } } ||
            !Integer(method.GenericArguments[0]) ||
            method.ElementMethod is not { Name: "CreateTruncating", HasThis: false, ExplicitThis: false,
                Parameters.Count: 1, GenericParameters.Count: 1,
                CallingConvention: MethodCallingConvention.Generic } declaration ||
            declaration.Parameters[0].ParameterType is not
                GenericParameter { Type: GenericParameterType.Method, Position: 0 } ||
            declaration.ReturnType is not GenericParameter { Type: GenericParameterType.Type, Position: 0 } ||
            !Satisfies(method.DeclaringType, receiver) ||
            ((GenericInstanceType)method.DeclaringType).ElementType.FullName != NumberBase)
        {
            return false;
        }
        RuntimeModels.ValidateSignature(method);
        RuntimeModels.ValidateTypeIdentity(receiver, receiver.Module);
        return true;
    }
}
