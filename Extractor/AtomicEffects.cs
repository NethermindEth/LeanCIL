using System.Reflection.Metadata.Ecma335;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Srm = System.Reflection.Metadata;

namespace Nethermind.LeanCIL;

/// <summary>The selected Int32 imports and the class field operand each one consumes.</summary>
internal static class AtomicEffects
{
    const string ReadOwner = "System.Threading.Volatile";
    const string ExchangeOwner = "System.Threading.Interlocked";
    const string Integer = "System.Int32";
    static readonly TypeLevel Volatile =
        new(MetadataName.OfText("System.Threading"), MetadataName.OfText("Volatile"));
    static readonly TypeLevel Interlocked =
        new(MetadataName.OfText("System.Threading"), MetadataName.OfText("Interlocked"));

    internal static bool Selects(string assembly, MethodSelector.Parsed signature) =>
        assembly == PlatformAssemblies.SystemThreading.ToDisplay() && signature.Return == Integer &&
        (signature.Type, signature.Method, signature.Parameters) is
            (ReadOwner, "Read", ["System.Int32&"]) or
            (ExchangeOwner, "CompareExchange", ["System.Int32&", Integer, Integer]);

    const byte I4 = (byte)Srm.SignatureTypeCode.Int32;
    const byte ByRef = (byte)Srm.SignatureTypeCode.ByReference;
    const byte StaticMethod = (byte)Srm.SignatureKind.Method;

    static bool Int32(TypeReference type) => ExternalEffects.RuntimeElement(type, MetadataType.Int32);

    /// <summary>The first parameter must be a plain writable reference to the exact runtime integer.</summary>
    internal static bool Matches(MethodReference reference)
    {
        var owner = reference.DeclaringType;
        if (reference.MetadataToken is not { TokenType: TokenType.MemberRef, RID: > 0 } token ||
            owner.MetadataToken.TokenType != TokenType.TypeRef || owner.IsValueType || owner is TypeSpecification ||
            !Int32(reference.ReturnType) ||
            reference.Parameters is not [{ ParameterType: ByReferenceType address, IsIn: false }, ..] ||
            !Int32(address.ElementType)) return false;
        bool matches = (owner.FullName, reference.Name, reference.Parameters) switch
        {
            (ReadOwner, "Read", [_]) =>
                IdentityRows.TopLevelMatches(owner, Volatile, PlatformAssemblies.SystemThreading),
            (ExchangeOwner, "CompareExchange", [_, var replacement, var expected]) =>
                IdentityRows.TopLevelMatches(owner, Interlocked, PlatformAssemblies.SystemThreading) &&
                Int32(replacement.ParameterType) && Int32(expected.ParameterType),
            _ => false
        };
        if (!matches || PinnedAssemblies.Active is not { } pins) return false;
        var image = pins.IdentityMetadata(reference.Module);
        var member = image.Reader.GetMemberReference(MetadataTokens.MemberReferenceHandle((int)token.RID));
        if (MetadataTokens.GetToken(member.Parent) != owner.MetadataToken.ToInt32() ||
            IdentityRows.Name(image, member.Name) != MetadataName.OfText(reference.Name)) return false;
        // The display name omits AssemblyRef flags. Both the flags and the raw version must match.
        var type = image.Reader.GetTypeReference((Srm.TypeReferenceHandle)member.Parent);
        var scope = image.Reader.GetAssemblyReference((Srm.AssemblyReferenceHandle)type.ResolutionScope);
        if (scope.Flags != 0 || AssemblyVersion.Of(scope.Version) != PlatformAssemblies.Version) return false;
        var signature = image.Reader.GetBlobBytes(member.Signature);
        return reference.Parameters.Count == 1
            ? signature is [StaticMethod, 1, I4, ByRef, I4]
            : signature is [StaticMethod, 3, I4, ByRef, I4, I4, I4];
    }

    // A resolved MemberRef is insufficient. The address must name the caller's own mutable FieldDef.
    static bool MutableField(MethodDefinition method, FieldReference operand)
    {
        if (operand is not FieldDefinition field || field.Module != method.Module ||
            field.DeclaringType != method.DeclaringType || field.DeclaringType.HasGenericParameters ||
            field.DeclaringType.IsInterface || !ObjectTypes.Candidate(field.DeclaringType) ||
            field.MetadataToken is not { TokenType: TokenType.Field, RID: > 0 } token ||
            !Int32(field.FieldType) || PinnedAssemblies.Active is not { } pins) return false;
        var image = pins.Metadata(method.Module);
        var row = image.Reader.GetFieldDefinition(MetadataTokens.FieldDefinitionHandle((int)token.RID));
        var flags = (FieldAttributes)row.Attributes;
        return (flags & ~FieldAttributes.FieldAccessMask) == 0 &&
            (flags & FieldAttributes.FieldAccessMask) != FieldAttributes.FieldAccessMask &&
            MetadataTokens.GetToken(row.GetDeclaringType()) == method.DeclaringType.MetadataToken.ToInt32() &&
            !string.IsNullOrEmpty(field.Name) && IdentityRows.Name(image, row.Name).Text == field.Name &&
            row.GetRelativeVirtualAddress() == 0 && row.GetDefaultValue().IsNil &&
            image.Reader.GetBlobBytes(row.Signature) is [(byte)Srm.SignatureKind.Field, I4];
    }

    /// <summary>Each approved pair has one live field address and one selected consumer.</summary>
    internal static HashSet<Instruction> Sites(MethodDefinition method, ImportResolution imports,
        NativeOperands.Certificate native, InstructionIndex instructions)
    {
        HashSet<Instruction> sites = [];
        bool Entry(Instruction site) => instructions.IsTarget(site) || method.Body.ExceptionHandlers.Any(clause =>
            clause.TryStart == site || clause.HandlerStart == site || clause.FilterStart == site);
        foreach (var call in native.Incoming.Keys)
        {
            if (!imports.AtomicCall(call) || Entry(call)) continue;
            if (Address(method, call, Entry, native) is not { } address) continue;
            sites.Add(address);
            sites.Add(call);
        }
        return sites;
    }

    // Only straight-line expressions above the address can form the remaining integer arguments.
    static Instruction? Address(MethodDefinition method, Instruction call, Func<Instruction, bool> entry,
        NativeOperands.Certificate native)
    {
        var target = (MethodReference)call.Operand;
        var arguments = native.Incoming[call];
        int count = target.Parameters.Count;
        if (target.Module != method.Module || arguments.Length < count ||
            arguments[^count].Kind != NativeOperands.Kind.Reference ||
            arguments.Skip(arguments.Length - count + 1).Any(value => value.Kind != NativeOperands.Kind.Word32))
            return null;
        int needed = count - 1;
        for (var site = call.Previous; site != null; site = site.Previous)
        {
            if (!native.Incoming.TryGetValue(site, out var stack)) return null;
            if (needed == 0)
            {
                bool receiver = stack is [.., { Kind: NativeOperands.Kind.Object or NativeOperands.Kind.NullObject }];
                return receiver && site is { OpCode.Code: Code.Ldflda, Operand: FieldReference field } &&
                    MutableField(method, field) ? site : null;
            }
            if (entry(site)) return null;
            switch (site.OpCode.Code)
            {
                case Code.Ldarg or Code.Ldarg_S or Code.Ldarg_0 or Code.Ldarg_1 or Code.Ldarg_2 or Code.Ldarg_3:
                case Code.Ldloc or Code.Ldloc_S or Code.Ldloc_0 or Code.Ldloc_1 or Code.Ldloc_2 or Code.Ldloc_3:
                case Code.Ldc_I4 or Code.Ldc_I4_S or Code.Ldc_I4_M1 or Code.Ldc_I4_0 or Code.Ldc_I4_1:
                case Code.Ldc_I4_2 or Code.Ldc_I4_3 or Code.Ldc_I4_4 or Code.Ldc_I4_5 or Code.Ldc_I4_6:
                case Code.Ldc_I4_7 or Code.Ldc_I4_8:
                    needed--;
                    break;
                case Code.Ldfld when site.Operand is FieldReference member && Int32(member.FieldType):
                    break;
                case Code.Add or Code.Sub:
                    needed++;
                    break;
                default:
                    return null;
            }
        }
        return null;
    }
}
