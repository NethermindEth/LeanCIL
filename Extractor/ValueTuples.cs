using Mono.Cecil;

namespace Nethermind.LeanCIL;

// ValueTuple`2 and ValueTuple`3 are auto layout: CoreCLR keeps their items in declaration order only
// when all have the same width.
internal static class ValueTuples
{
    static int? Arity(string name) => name switch
    {
        "System.ValueTuple`2" => 2,
        "System.ValueTuple`3" => 3,
        _ => null
    };

    internal static bool Is(TypeReference type) =>
        type is GenericInstanceType tuple && Arity(tuple.ElementType.FullName) is { } arity &&
        tuple.GenericArguments.Count == arity &&
        RuntimeModels.ExactScope(tuple.ElementType, PlatformAssemblies.SystemRuntime);

    // Only primitive element codes may supply the fields of a certified tuple layout.
    internal static void RequirePrimitiveArguments(GenericInstanceType tuple)
    {
        foreach (var argument in tuple.GenericArguments)
            if (!StructuralSignatures.Current.IsPrimitiveElement(argument))
                throw new InvalidDataException($"Unsupported field type: {argument.FullName}");
    }

    // Item1 to ItemN with the instance's type arguments, checked against the resolved runtime definition.
    internal static MetadataValidation.InstanceField[] Fields(TypeReference type)
    {
        var tuple = (GenericInstanceType)type;
        RequirePrimitiveArguments(tuple);
        var arity = tuple.GenericArguments.Count;
        var definition = tuple.ElementType.Resolve() ?? throw new InvalidDataException($"Unresolved aggregate: {type.FullName}");
        var fields = definition.Fields.Where(field => !field.IsStatic).ToArray();
        if (!tuple.IsValueType || !tuple.ElementType.IsValueType || !definition.IsValueType || !definition.IsAutoLayout ||
            definition.FullName != tuple.ElementType.FullName ||
            definition.Module.Assembly.Name.Name != "System.Private.CoreLib" ||
            definition.BaseType is not { FullName: "System.ValueType" } ||
            definition.GenericParameters.Count != arity ||
            definition.PackingSize > 0 || definition.ClassSize > 0 || fields.Length != arity ||
            fields.Select((field, index) => field.Name == $"Item{index + 1}" &&
                field.FieldType is GenericParameter { Type: GenericParameterType.Type } parameter && parameter.Position == index).Contains(false))
            throw new InvalidDataException($"Unsupported aggregate layout: {type.FullName}");
        return [.. fields.Select((field, index) => new MetadataValidation.InstanceField(field.Name, tuple.GenericArguments[index], field))];
    }

    // Modelled DivRem results store Quotient at offset 0 and Remainder at the element width.
    internal static void RequirePair(TypeReference type, ModuleDefinition module, string architecture = "scalar")
    {
        if (((GenericInstanceType)type).GenericArguments.Count != 2)
            throw new InvalidDataException($"Unsupported aggregate layout: {type.FullName}");
        MetadataValidation.AggregateInfo layout = MetadataValidation.AggregateLayout(type, module, architecture);
        var fields = Fields(type);
        var width = MetadataValidation.PrimitiveWidth(fields[0].Type);
        if (layout.Size != 2 * width || layout.Offsets[fields[0].Definition.FullName] != 0 ||
            layout.Offsets[fields[1].Definition.FullName] != width)
            throw new InvalidDataException($"Unsupported aggregate layout: {type.FullName}");
    }

    /// <summary>
    /// <c>newobj</c> of the tuple's item-wise constructor, <c>.ctor(!0, ..., !n)</c>, on items of one integer type;
    /// the model stores each argument in its item.
    /// </summary>
    /// <remarks>The Lean models are filed under homogeneous tuple identities only.</remarks>
    internal static bool Constructor(MethodReference reference, string architecture)
    {
        if (reference is not { Name: ".ctor", HasThis: true, ExplicitThis: false } ||
            reference is GenericInstanceMethod ||
            reference.HasGenericParameters || reference.CallingConvention != MethodCallingConvention.Default ||
            reference.ReturnType.MetadataType != MetadataType.Void || !Is(reference.DeclaringType) ||
            reference.Parameters.Count != ((GenericInstanceType)reference.DeclaringType).GenericArguments.Count ||
            reference.Parameters.Select((parameter, index) => parameter.ParameterType is GenericParameter
                { Type: GenericParameterType.Type } item && item.Position == index).Contains(false) ||
            ((GenericInstanceType)reference.DeclaringType).GenericArguments is var items &&
            items.Any(argument => argument.MetadataType != items[0].MetadataType ||
                argument.MetadataType is not (MetadataType.SByte or MetadataType.Byte or MetadataType.Int16 or
                    MetadataType.UInt16 or MetadataType.Int32 or MetadataType.UInt32 or MetadataType.Int64 or
                    MetadataType.UInt64 or MetadataType.IntPtr or MetadataType.UIntPtr))) return false;
        RuntimeModels.ValidateSignature(reference, architecture);
        MetadataValidation.AggregateLayout(reference.DeclaringType, reference.Module, architecture);
        return true;
    }
}
