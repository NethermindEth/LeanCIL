using Mono.Cecil;

namespace Nethermind.LeanCIL;

/// <summary>
/// The string members a body may use without an extracted body: <c>new string(char, int)</c>, which Lean's
/// <c>stringFill</c> runtime model runs, and the static <c>String.Empty</c>, which Lean decodes as <c>ldstr ""</c>
/// because CoreCLR stores the interned empty literal in it.
/// </summary>
internal static class StringModels
{
    private static readonly TypeLevel StringOwner =
        new(MetadataName.OfText("System"), MetadataName.OfText("String"));
    private static readonly MetadataName EmptyName = MetadataName.OfText("Empty");

    /// <summary><c>instance void [System.Runtime]System.String::.ctor(char, int32)</c> under <c>newobj</c>.</summary>
    internal static bool FillConstructor(MethodReference reference, string architecture)
    {
        if (reference is not { Name: ".ctor", HasThis: true, ExplicitThis: false, Parameters.Count: 2 } ||
            reference is GenericInstanceMethod || reference.CallingConvention != MethodCallingConvention.Default ||
            reference.ReturnType.MetadataType != MetadataType.Void ||
            reference.Parameters[0].ParameterType.MetadataType != MetadataType.Char ||
            reference.Parameters[1].ParameterType.MetadataType != MetadataType.Int32 ||
            reference.DeclaringType is TypeSpecification ||
            !IdentityRows.TopLevelMatches(reference.DeclaringType, StringOwner, PlatformAssemblies.SystemRuntime))
        {
            return false;
        }
        RuntimeModels.ValidateSignature(reference, architecture);
        return true;
    }

    /// <summary>Whether a field load is named <c>String.Empty</c>, before identity checks.</summary>
    internal static bool EmptyFieldQuery(FieldReference reference) =>
        reference.Name == "Empty" && reference.DeclaringType is
            { Namespace: "System", Name: "String", DeclaringType: null };

    /// <summary>
    /// Whether a load names System.Runtime's static readonly <c>String.Empty</c>, which holds the interned empty
    /// literal. A lookalike of that name throws.
    /// </summary>
    internal static bool EmptyField(FieldReference reference)
    {
        if (!EmptyFieldQuery(reference))
        {
            return false;
        }
        var exactReference = reference.DeclaringType is not TypeSpecification &&
            IdentityRows.TopLevelMatches(reference.DeclaringType, StringOwner, PlatformAssemblies.SystemRuntime) &&
            MetadataName.OfText(reference.Name) == EmptyName &&
            reference.FieldType.MetadataType == MetadataType.String;
        // Resolve only exact references: a forged assembly scope must not reach the resolver.
        var field = exactReference ? reference.Resolve() : null;
        if (field is null || MetadataName.OfText(field.Name) != EmptyName ||
            field.FieldType.MetadataType != MetadataType.String ||
            !field.IsStatic || !field.IsInitOnly || !field.IsPublic || field.HasConstant ||
            (field.Attributes & FieldAttributes.HasFieldRVA) != 0)
        {
            throw new InvalidDataException($"Unsupported static field load: {reference.FullName} " +
                $"[{reference.DeclaringType.Scope.Name}]\n  Only System.Runtime's static readonly " +
                "String.Empty is the interned empty literal.");
        }
        return true;
    }
}
