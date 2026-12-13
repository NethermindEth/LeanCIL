using Mono.Cecil;

namespace Nethermind.LeanCIL;

// ValueTuple`2 is auto layout: CoreCLR keeps Item1 before Item2 only when both have the same width.
internal static class ValueTuples
{
    internal static bool Is(TypeReference type) =>
        type is GenericInstanceType { ElementType.FullName: "System.ValueTuple`2", GenericArguments.Count: 2 } tuple &&
        RuntimeModels.ExactScope(tuple.ElementType, PlatformAssemblies.SystemRuntime);

    // Only primitive element codes may supply the fields of a certified pair layout.
    internal static void RequirePrimitiveArguments(GenericInstanceType tuple)
    {
        foreach (var argument in tuple.GenericArguments)
            if (!StructuralSignatures.Current.IsPrimitiveElement(argument))
                throw new InvalidDataException($"Unsupported field type: {argument.FullName}");
    }

    // Item1 and Item2 with the instance's type arguments, checked against the resolved runtime definition.
    internal static MetadataValidation.InstanceField[] Fields(TypeReference type)
    {
        var tuple = (GenericInstanceType)type;
        RequirePrimitiveArguments(tuple);
        var fields = RuntimeModels.CoreLibraryStructFields(tuple, "System.ValueTuple`2", 2, sequential: false);
        if (fields.Length != 2 ||
            fields.Select((field, index) => field.Name == $"Item{index + 1}" &&
                field.FieldType is GenericParameter { Type: GenericParameterType.Type } parameter && parameter.Position == index).Contains(false))
            throw new InvalidDataException($"Unsupported aggregate layout: {type.FullName}");
        return [.. fields.Select((field, index) => new MetadataValidation.InstanceField(field.Name, tuple.GenericArguments[index], field))];
    }

    // Modelled DivRem results store Quotient at offset 0 and Remainder at the element width.
    internal static void RequirePair(TypeReference type, ModuleDefinition module, string architecture = "scalar")
    {
        MetadataValidation.AggregateInfo layout = MetadataValidation.AggregateLayout(type, module, architecture);
        var fields = Fields(type);
        var width = MetadataValidation.PrimitiveWidth(fields[0].Type);
        if (layout.Size != 2 * width || layout.Offsets[fields[0].Definition.FullName] != 0 ||
            layout.Offsets[fields[1].Definition.FullName] != width)
            throw new InvalidDataException($"Unsupported aggregate layout: {type.FullName}");
    }
}
