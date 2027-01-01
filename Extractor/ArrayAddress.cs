using System.Reflection.Metadata.Ecma335;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Srm = System.Reflection.Metadata;

namespace Nethermind.LeanCIL;

/// <summary>The runtime-provided int32&amp; int32[,]::Address(int32,int32) member of a rectangular array.</summary>
internal static class ArrayAddress
{
    const byte Array = (byte)Srm.SignatureTypeCode.Array;
    const byte Instance = (byte)Srm.SignatureAttributes.Instance;
    const byte ByRef = (byte)Srm.SignatureTypeCode.ByReference;
    const byte Int32 = (byte)Srm.SignatureTypeCode.Int32;

    /// <summary>Only a readonly. call can carry the special MemberRef operand.</summary>
    internal static bool ValidCall(Instruction call)
    {
        if (call is not { OpCode.Code: Code.Call, Previous: { OpCode.Code: Code.Readonly, Operand: null },
                Operand: MethodReference { MetadataToken: { TokenType: TokenType.MemberRef, RID: > 0 } token,
                    DeclaringType: ArrayType { Rank: 2 }, Name: "Address" } member } ||
            PinnedAssemblies.Active is not { } pins) return false;
        var image = pins.Metadata(member.Module);
        var row = image.Reader.GetMemberReference(MetadataTokens.MemberReferenceHandle((int)token.RID));
        return Matches(image, row);
    }

    /// <summary>Check both signatures. The array has no sizes and only zero lower bounds.</summary>
    internal static bool Matches(MetadataImage image, Srm.MemberReference member)
    {
        if (member.Parent.Kind != Srm.HandleKind.TypeSpecification || member.Parent.IsNil ||
            IdentityRows.Name(image, member.Name).Text != "Address") return false;
        var parent = image.Reader.GetTypeSpecification((Srm.TypeSpecificationHandle)member.Parent);
        var shape = image.Reader.GetBlobBytes(parent.Signature);
        if (shape is not [Array, Int32, 2, 0, var bounds, ..] || bounds > 2 ||
            shape.Length != 5 + bounds || shape.AsSpan(5).ContainsAnyExcept((byte)0)) return false;
        return image.Reader.GetBlobBytes(member.Signature) is [Instance, 2, ByRef, Int32, Int32, Int32];
    }
}
