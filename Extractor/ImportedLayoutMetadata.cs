using Mono.Cecil;

namespace Nethermind.LeanCIL;

/// <summary>The original #Strings bytes of one nominal layout declaration level.</summary>
internal sealed record ContractLayoutLevel(byte[] Namespace, byte[] Name)
{
    internal static ContractLayoutLevel[] Read(TypeDefinition definition)
    {
        var metadata = PinnedAssemblies.Active!.IdentityMetadata(definition.Module);
        var type = TypeIdentity.Of(definition, metadata);
        return [.. type.Enclosing.Append(new(type.Namespace, type.Name))
            .Select(level => new ContractLayoutLevel(level.Namespace.Bytes.ToArray(), level.Name.Bytes.ToArray()))];
    }

    internal static string Lean(ContractLayoutLevel[] levels) =>
        "[" + string.Join(", ", levels.Select(level =>
            new TypeLevel(MetadataName.FromBytes(level.Namespace), MetadataName.FromBytes(level.Name)).ToLean())) + "]";
}

internal sealed record ContractLayoutField(string Name, ContractType Type, string Storage, int? Offset);
internal sealed record ContractLayout(string Identity, string Scope, string Name, bool IsValueType,
    ContractType BaseType, bool Explicit, bool Auto, int Packing, int DeclaredSize, ContractLayoutField[] Fields,
    ContractLayoutLevel[] Declaration);

internal static class ImportedLayoutMetadata
{
    /// <summary>One sidecar layout and the pinned TypeDef that supplies its fields and offsets.</summary>
    internal sealed record SelectedLayout(TypeDefinition Definition, ContractLayout Layout);

    internal static SelectedLayout[] ForType(TypeReference reference, ModuleDefinition selected, string architecture)
    {
        List<SelectedLayout> layouts = [];
        Include(Definition(reference, selected), selected, architecture, layouts, [], []);
        return layouts.ToArray();
    }

    internal static void ValidatePublished(ContractLayout[] layouts)
    {
        if (layouts.Any(layout => layout is null || string.IsNullOrWhiteSpace(layout.Name) ||
                string.IsNullOrWhiteSpace(layout.Scope) || layout.Identity != layout.Scope + "::" + layout.Name ||
                !layout.IsValueType || layout.Fields is null || layout.BaseType is null ||
                layout.Declaration is not { Length: > 0 } ||
                layout.Declaration.Any(level => level?.Namespace is null || level.Name is null)) ||
            layouts.Select(layout => layout.Identity).Distinct(StringComparer.Ordinal).Count() != layouts.Length)
            throw new InvalidDataException("Invalid or duplicate imported layout metadata.");
        foreach (ContractLayout layout in layouts)
        {
            ContractMethodMetadata.ValidateType(layout.BaseType);
            if (layout.Fields.Any(field => field is null || string.IsNullOrWhiteSpace(field.Name) ||
                    field.Storage is not ("aggregate" or "signed8" or "unsigned8" or "boolean" or "signed16" or
                        "unsigned16" or "character" or "signed32" or "unsigned32" or "signed64" or "unsigned64" or
                        "nativeInt" or "nativeUInt")) ||
                layout.Fields.Select(field => field.Name).Distinct(StringComparer.Ordinal).Count() != layout.Fields.Length)
                throw new InvalidDataException("Invalid imported layout field metadata.");
            foreach (ContractLayoutField field in layout.Fields) ContractMethodMetadata.ValidateType(field.Type);
        }
    }

    internal static SelectedLayout[] Signature(MethodReference method, ModuleDefinition selected, string architecture)
    {
        List<TypeDefinition> roots = [];
        foreach (TypeReference parameter in CallReturnType.Parameters(method))
        {
            ContractMethodMetadata.RejectModifiers(parameter);
            if (ContractMethodMetadata.Primitive(parameter) || ContractMethodMetadata.PrimitiveSpan(parameter) is not null)
                continue;
            if (parameter is not ByReferenceType reference)
                throw new InvalidDataException("Imported structs require managed-reference parameters (or spans of primitive integers): " + parameter.FullName);
            if (!ContractMethodMetadata.Primitive(reference.ElementType)) roots.Add(Definition(reference.ElementType, selected));
        }
        TypeReference returned = CallReturnType.Resolve(method);
        if (returned.MetadataType != MetadataType.Void && !ContractMethodMetadata.Primitive(returned))
            throw new InvalidDataException("Imported returns require void or a primitive integer.");
        List<SelectedLayout> layouts = [];
        HashSet<TypeDefinition> active = [];
        HashSet<TypeDefinition> included = [];
        foreach (TypeDefinition root in roots.OrderBy(type => type.FullName, StringComparer.Ordinal))
            Include(root, selected, architecture, layouts, active, included);
        return layouts.ToArray();
    }

    internal static TypeDefinition Definition(TypeReference reference, ModuleDefinition selected)
    {
        // A sidecar names layouts by full name. Its entry must be unique in the selected assembly.
        TypeDefinition[] matches = selected.GetTypes().Where(type => type.FullName == reference.FullName).ToArray();
        if (reference.Scope is ModuleDefinition module && !ReferenceEquals(module, selected) ||
            reference.Scope is not (ModuleDefinition or AssemblyNameReference) ||
            reference is TypeSpecification || !reference.IsValueType || matches.Length != 1 || !matches[0].IsValueType ||
            StructuralSignatures.Current.Type(reference) != StructuralSignatures.Current.Type(matches[0]))
            throw new InvalidDataException("Imported value type is not directly defined in its pinned implementation: " + reference.FullName);
        return matches[0];
    }

    static void Include(TypeDefinition type, ModuleDefinition selected, string architecture, List<SelectedLayout> layouts,
        HashSet<TypeDefinition> active, HashSet<TypeDefinition> included)
    {
        string identity = LayoutEvidence.Identity(type);
        if (included.Contains(type)) return;
        if (active.Count >= 128 || !active.Add(type))
            throw new InvalidDataException("Recursive imported layout: " + identity);
        MetadataValidation.Layout(type, selected, architecture);
        foreach (MetadataValidation.InstanceField field in MetadataValidation.Fields(type))
            if (MetadataValidation.IsAggregate(field.Type, selected))
                Include(Definition(field.Type, selected), selected, architecture, layouts, active, included);
        ContractLayoutField[] fields = MetadataValidation.Fields(type).Select(field =>
        {
            ContractMethodMetadata.RejectModifiers(field.Type);
            return new ContractLayoutField(field.Name, ContractType.Read(field.Type), Storage(field.Type, selected),
                field.Definition.Offset < 0 ? null : field.Definition.Offset);
        }).ToArray();
        layouts.Add(new(type, new(identity, selected.Assembly.Name.FullName, type.FullName, type.IsValueType,
            ContractType.Read(type.BaseType), type.IsExplicitLayout, type.IsAutoLayout,
            type.PackingSize, type.ClassSize, fields, ContractLayoutLevel.Read(type))));
        active.Remove(type);
        included.Add(type);
    }

    static string Storage(TypeReference type, ModuleDefinition selected)
    {
        if (MetadataValidation.IsAggregate(type, selected)) return "aggregate";
        return EnumTypes.Storage(type).FullName switch
        {
            "System.SByte" => "signed8", "System.Byte" => "unsigned8", "System.Boolean" => "boolean",
            "System.Int16" => "signed16", "System.UInt16" => "unsigned16", "System.Char" => "character",
            "System.Int32" => "signed32", "System.UInt32" => "unsigned32",
            "System.Int64" => "signed64", "System.UInt64" => "unsigned64",
            "System.IntPtr" => "nativeInt", "System.UIntPtr" => "nativeUInt",
            _ => throw new InvalidDataException("Unsupported imported layout field: " + type.FullName)
        };
    }

    internal static string RawLean(ContractLayout[] layouts)
    {
        Dictionary<string, int> indices = layouts.Select((layout, index) => (layout.Identity, Index: index))
            .ToDictionary(item => item.Identity, item => item.Index, StringComparer.Ordinal);
        string Field(ContractLayoutField field)
        {
            var type = field.Storage == "aggregate" ? $".aggregate {indices[$"{field.Type.Scope}::{field.Type.Name}"]}"
                : $".{field.Storage}";
            var offset = field.Offset is int value ? $"some {LeanText.Integer(value)}" : "none";
            return $$"""{ type := {{type}}, offset := {{offset}} }""";
        }
        var rows = layouts.Select(layout =>
        {
            var identity = IdentityText.Quote(layout.Identity);
            var kind = $"explicit := {LeanText.Bool(layout.Explicit)}, auto := {LeanText.Bool(layout.Auto)}";
            var size = LeanText.LayoutSize(layout.Packing, layout.DeclaredSize);
            var fields = string.Join(", ", layout.Fields.Select(Field));
            var key = $"identity := {identity}, declaration := {ContractLayoutLevel.Lean(layout.Declaration)}";
            return $$"""{ {{key}}, {{kind}}, {{size}}, fields := [{{fields}}] }""";
        });
        return $"[{string.Join(", ", rows)}]";
    }

    internal static string ComputedLean(SelectedLayout[] layouts, string architecture) =>
        "#[" + string.Join(", ", layouts.Select(layout =>
        {
            TypeDefinition type = layout.Definition;
            var selected = type.Module;
            MetadataValidation.AggregateInfo computed = MetadataValidation.AggregateLayout(type, selected, architecture);
            return "⟨⟨" + computed.Size + ", [" + string.Join(", ", MetadataValidation.Fields(type).Select(field =>
                "⟨" + computed.Offsets[field.Definition.FullName] + ", " +
                MetadataValidation.FieldSize(field.Type, selected, architecture) + ", " +
                LeanText.Bool(MetadataValidation.IsAggregate(field.Type, selected)) + "⟩")) + "]⟩, " +
                computed.Alignment + ", [" + string.Join(", ", computed.Spans.Select(span => span.ToLean())) + "]⟩";
        })) + "]";

    internal static int[] Projection(ContractLayout[] layouts, IEnumerable<string> artifactIdentities)
    {
        string[] identities = artifactIdentities.ToArray();
        return layouts.Select(layout =>
        {
            int[] matches = identities.Select((identity, index) => (identity, index))
                .Where(item => item.identity == layout.Identity).Select(item => item.index).ToArray();
            return matches.Length == 1 ? matches[0] :
                throw new InvalidDataException("Missing or duplicate artifact layout: " + layout.Identity);
        }).ToArray();
    }
}
