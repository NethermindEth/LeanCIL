using System.Reflection.Metadata.Ecma335;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Srm = System.Reflection.Metadata;

namespace Nethermind.LeanCIL;

/// <summary>The primitive element code and rank of a rectangular array's intrinsic Address member.
/// Only an unreachable readonly. call can carry this operand.</summary>
internal readonly record struct ArrayAddress(byte Element, byte Rank)
{
    const byte Array = (byte)Srm.SignatureTypeCode.Array;
    const byte Instance = (byte)Srm.SignatureAttributes.Instance;
    const byte ByRef = (byte)Srm.SignatureTypeCode.ByReference;
    const byte Index = (byte)Srm.SignatureTypeCode.Int32;
    const int MaxRank = 32;

    static bool Primitive(byte element) => (Srm.SignatureTypeCode)element is
        >= Srm.SignatureTypeCode.Boolean and <= Srm.SignatureTypeCode.String or
        Srm.SignatureTypeCode.IntPtr or Srm.SignatureTypeCode.UIntPtr or Srm.SignatureTypeCode.Object;

    /// <summary>Only a readonly. call can carry the special MemberRef operand.</summary>
    internal static ArrayAddress? Read(Instruction call)
    {
        if (call is not { OpCode.Code: Code.Call, Previous: { OpCode.Code: Code.Readonly, Operand: null },
                Operand: MethodReference { MetadataToken: { TokenType: TokenType.MemberRef, RID: > 0 } token,
                    DeclaringType: ArrayType, Name: "Address" } member } ||
            PinnedAssemblies.Active is not { } pins) return null;
        var image = pins.Metadata(member.Module);
        var row = image.Reader.GetMemberReference(MetadataTokens.MemberReferenceHandle((int)token.RID));
        return Read(image, row);
    }

    /// <summary>Both signatures use the same element. Every count and zero bound fits in one byte.</summary>
    internal static ArrayAddress? Read(MetadataImage image, Srm.MemberReference member)
    {
        if (member.Parent.Kind != Srm.HandleKind.TypeSpecification || member.Parent.IsNil ||
            IdentityRows.Name(image, member.Name).Text != "Address") return null;
        var parent = image.Reader.GetTypeSpecification((Srm.TypeSpecificationHandle)member.Parent);
        var shape = image.Reader.GetBlobBytes(parent.Signature);
        if (shape is not [Array, var element, var rank, 0, var bounds, ..] ||
            !Primitive(element) || rank is < 2 or > MaxRank || bounds > rank || shape.Length != 5 + bounds ||
            shape.AsSpan(5).ContainsAnyExcept((byte)0)) return null;
        var signature = image.Reader.GetBlobBytes(member.Signature);
        if (signature is not [Instance, var count, ByRef, var result, ..] ||
            count != rank || result != element || signature.Length != 4 + rank ||
            signature.AsSpan(4).ContainsAnyExcept(Index)) return null;
        return new(element, rank);
    }
}
