using System.Reflection.Metadata.Ecma335;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Srm = System.Reflection.Metadata;

namespace Nethermind.LeanCIL;

/// <summary>The FieldDef signature and uses of a C# static volatile int in unreachable code.</summary>
internal static class VolatileFields
{
    static readonly TypeLevel Marker = new(MetadataName.OfText("System.Runtime.CompilerServices"),
        MetadataName.OfText("IsVolatile"));

    /// <summary>The exact TypeRef of a single required modifier directly on ELEMENT_TYPE_I4.</summary>
    internal static uint? Modifier(MetadataImage image, Srm.FieldDefinition field)
    {
        var flags = (FieldAttributes)field.Attributes;
        if ((flags & ~FieldAttributes.FieldAccessMask) != FieldAttributes.Static ||
            (flags & FieldAttributes.FieldAccessMask) == FieldAttributes.FieldAccessMask) return null;
        var blob = image.Reader.GetBlobReader(field.Signature);
        if (blob.Length < 4 || blob.ReadByte() != (byte)Srm.SignatureKind.Field ||
            blob.ReadByte() != (byte)Srm.SignatureTypeCode.RequiredModifier) return null;
        var handle = blob.ReadTypeHandle();
        if (handle.Kind != Srm.HandleKind.TypeReference || handle.IsNil || blob.RemainingBytes != 1 ||
            blob.ReadByte() != (byte)Srm.SignatureTypeCode.Int32) return null;
        // The compressed TypeDefOrRef between FIELD, CMOD_REQD and I4 must use its shortest encoding.
        var coded = MetadataTokens.GetRowNumber(handle) * 4 + 1;
        var width = coded < 0x80 ? 1 : coded < 0x4000 ? 2 : 4;
        if (blob.Length != 3 + width) return null;
        var token = (uint)MetadataTokens.GetToken(handle);
        var row = image.TopLevelTypeName(token);
        if (row is null || row.Level != Marker || row.ResolutionScope >> 24 != 0x23) return null;
        var rid = (int)(row.ResolutionScope & 0x00FFFFFF);
        if (rid == 0 || rid > image.Count((int)TableIndex.AssemblyRef)) return null;
        var scope = image.Reader.GetAssemblyReference(MetadataTokens.AssemblyReferenceHandle(rid));
        // The emitted modifier names the declared scope, including its original version.
        if (scope.Flags != 0 || AssemblyVersion.Of(scope.Version) != PlatformAssemblies.Version) return null;
        return image.AssemblyIdentity(row.ResolutionScope) == PlatformAssemblies.SystemRuntime ? token : null;
    }

    static bool Matches(FieldDefinition field, MetadataImage image)
    {
        if (!field.IsStatic || field.DeclaringType.HasGenericParameters ||
            field.FieldType is not RequiredModifierType modified ||
            modified.ElementType.MetadataType != MetadataType.Int32 ||
            GenericEvidence.RuntimePrimitive(modified.ElementType) is null) return false;
        var handle = MetadataTokens.FieldDefinitionHandle((int)field.MetadataToken.RID);
        var marker = Modifier(image, image.Reader.GetFieldDefinition(handle));
        return marker == modified.ModifierType.MetadataToken.ToUInt32();
    }

    /// <summary>A modified field token can occur only in a volatile load or store in its defining module.</summary>
    internal static bool ValidUse(ModuleDefinition module, MetadataImage image, Instruction instruction)
    {
        var prefixed = instruction.OpCode.Code is Code.Ldsfld or Code.Stsfld &&
            instruction.Previous is { OpCode.Code: Code.Volatile, Operand: null };
        return prefixed && instruction.Operand is FieldDefinition field &&
            field.Module == module && Matches(field, image);
    }
}
