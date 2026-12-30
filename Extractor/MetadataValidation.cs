using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

internal static class MetadataValidation
{
    sealed record RefLikeMetadata(bool IsByRefLike);

    internal static bool IsByRefLike(TypeReference type) =>
        EnumTypes.Cached(type, RefLikeMarker).IsByRefLike;

    static RefLikeMetadata RefLikeMarker(TypeReference type)
    {
        var markers = type.Resolve().CustomAttributes.Where(attribute =>
            attribute.AttributeType.FullName == "System.Runtime.CompilerServices.IsByRefLikeAttribute").ToArray();
        if (markers.Length == 0) return new(false);
        var marker = markers[0];
        var constructor = marker.Constructor;
        if (markers.Length != 1 || marker.AttributeType is TypeSpecification ||
            !RuntimeModels.ExactScope(marker.AttributeType, PlatformAssemblies.SystemRuntime) ||
            constructor.Name != ".ctor" || !constructor.HasThis || constructor.ExplicitThis ||
            constructor.CallingConvention != MethodCallingConvention.Default ||
            constructor.HasGenericParameters || constructor.Parameters.Count != 0 ||
            constructor.ReturnType.MetadataType != MetadataType.Void ||
            marker.HasConstructorArguments || marker.HasFields || marker.HasProperties)
            throw new InvalidDataException("Unsupported byref-like marker: " + type.FullName);
        return new(true);
    }

    static string ScopeName(IMetadataScope scope) => scope switch
    {
        AssemblyNameReference assembly => assembly.Name,
        ModuleDefinition module => module.Assembly?.Name.Name ?? module.Name,
        _ => scope.Name
    };

    static InvalidDataException Call(string reason, MethodReference reference, MethodDefinition caller,
        Instruction instruction, string? detail = null, Exception? inner = null) =>
        Rejections.Tag(Rejection.Call, new InvalidDataException(
            $"{reason}: {reference.FullName}\n  Caller: {caller.FullName} at IL_{instruction.Offset:x4}" +
            (detail is null ? "" : "\n  " + detail), inner));

    // A pinned exception class is constructed as a local allocation and thrown as the object it is.
    static bool ThrowsDeclaredClass(MethodReference constructor) =>
        ObjectTypes.Is(constructor.DeclaringType) && ObjectTypes.InheritedSlots(constructor.DeclaringType) != 0;

    /// <summary>
    /// Rejects an instance method of a class over System.Exception, or a field access on one, in a method without a
    /// bound base <c>Exception(string)</c> call: only that binding carries the CoreLib rows the class's lineage and
    /// field slots resolve through.
    /// </summary>
    static void ExceptionLineageCarried(MethodDefinition method, Instruction? site)
    {
        var owner = site is null ? method.HasThis ? method.DeclaringType : null
            : site.OpCode.Code is Code.Ldfld or Code.Stfld or Code.Ldflda && site.Operand is FieldReference field
                ? field.DeclaringType : null;
        if (owner is null || !ObjectTypes.Is(owner) || ObjectTypes.InheritedSlots(owner) == 0) return;
        throw new InvalidDataException($"Unsupported member of a System.Exception class: {owner.FullName}\n  " +
            "Only a constructor whose base call is System.Exception(string) carries the CoreLib rows the class's " +
            "lineage resolves through" + (site is null ? "." : $"; {site} needs them."));
    }

    // Names the method whose own metadata or body failed validation.
    static T InMethod<T>(MethodDefinition method, Func<T> validate)
    {
        try { return validate(); }
        catch (InvalidDataException error) when (Rejections.Of(error) is null)
        {
            throw new InvalidDataException($"{error.Message}\n  Method: {method.FullName}{Symbols.Locate(method, error.Message)}", error);
        }
    }

    internal static bool IsAggregate(TypeReference type, ModuleDefinition module) =>
        (type is not TypeSpecification && PinnedAssemblies.Declares(type, module) && type.IsValueType &&
            !EnumTypes.IsEnum(type) && !RuntimeModels.CoreIntegerDefinition(type)) ||
        ValueTuples.Is(type) || Nullables.Is(type) || GenericStructs.Is(type);

    internal static int PrimitiveWidth(TypeReference type) => EnumTypes.Storage(type).FullName switch
    {
        "System.Byte" or "System.SByte" or "System.Boolean" => 1,
        "System.Int16" or "System.UInt16" or "System.Char" => 2,
        "System.Int32" or "System.UInt32" => 4,
        // Every admitted profile is validated as 64-bit before type/layout validation.
        "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" => 8,
        _ => throw new InvalidDataException($"Unsupported field type: {type.FullName}")
    };

    internal static int? IntegerVectorWidth(TypeReference type)
    {
        if (type is not GenericInstanceType { GenericArguments.Count: 1 } vector ||
            !RuntimeModels.ExactScope(vector.ElementType, PlatformAssemblies.SystemRuntimeIntrinsics) ||
            !RuntimeModels.ExactScope(vector.GenericArguments[0], PlatformAssemblies.SystemRuntime) ||
            vector.GenericArguments[0].FullName is not ("System.Byte" or "System.Int32" or "System.UInt32" or
                "System.Int64" or "System.UInt64")) return null;
        return vector.ElementType.FullName switch
        {
            "System.Runtime.Intrinsics.Vector128`1" => 16,
            "System.Runtime.Intrinsics.Vector256`1" => 32,
            "System.Runtime.Intrinsics.Vector512`1" => 64,
            _ => null
        };
    }

    // Vector512 field alignment is not established by the admitted aggregate layout model.
    internal static int? VectorFieldWidth(TypeReference type) => IntegerVectorWidth(type) switch
    {
        16 => 16, 32 => 32, _ => null
    };

    /// <summary>A <c>Span&lt;T&gt;</c> or <c>ReadOnlySpan&lt;T&gt;</c> field of a byref-like struct.</summary>
    internal sealed record SpanFieldInfo(int Offset, int Width, bool Writable)
    {
        internal string ToLean() => $"⟨{Offset}, {Width}, {LeanText.Bool(Writable)}⟩";
    }

    internal sealed record AggregateInfo(int Size, int Alignment, IReadOnlyDictionary<string, int> Offsets)
    {
        internal IReadOnlyList<SpanFieldInfo> Spans { get; init; } = [];
    }

    // A span field holds a managed reference and a 32-bit length in 16 bytes at pointer alignment.
    const int SpanFieldSize = 16;
    const int SpanFieldAlignment = 8;

    // Type is the field's type as seen from the owner, after substituting a tuple's type arguments.
    internal sealed record InstanceField(string Name, TypeReference Type, FieldDefinition Definition);

    internal static InstanceField[] Fields(TypeReference owner) => ValueTuples.Is(owner) ? ValueTuples.Fields(owner) :
        Nullables.Is(owner) ? Nullables.Fields(owner) :
        [.. (owner.Resolve() ?? throw new InvalidDataException("Unresolved aggregate")).Fields
            .Where(field => !field.IsStatic).Select(field => new InstanceField(field.Name, owner is GenericInstanceType generic
                ? GenericStructs.Substitute(field.FieldType, generic) : field.FieldType, field))];

    internal static InstanceField InstanceFieldOf(FieldReference reference)
    {
        var definition = reference.Resolve() ?? throw new InvalidDataException("Unresolved aggregate field");
        if (definition.IsStatic || reference.Name != definition.Name ||
            StructuralSignatures.Current.Type(reference.FieldType) !=
                StructuralSignatures.Current.Type(definition.FieldType))
            throw new InvalidDataException("Mismatched aggregate field signature: " + reference.FullName);
        // The owner and the field resolve separately and must reach one definition, or the field is not the owner's.
        return Array.Find(Fields(reference.DeclaringType), field => field.Definition == definition) ??
            throw new InvalidDataException("Unresolved aggregate field: " + reference.FullName +
                " is not an instance field of its declaring type as resolved");
    }

    // A read-only validation/emission phase owns its context; metadata rewrites require a new one.
    internal sealed class LayoutContext(ModuleDefinition module, string architecture)
    {
        readonly Dictionary<StructuralSignatures.Signature, AggregateInfo> validated = [];
        readonly Dictionary<TypeReference, FieldSet> fields = new(ReferenceEqualityComparer.Instance);
        readonly Dictionary<TypeReference, (int Count, Dictionary<FieldDefinition, int> Slots)> classFields =
            new(ReferenceEqualityComparer.Instance);
        // Selected definitions of admitted imported layouts; the ambient resolver never supplies one.
        readonly Dictionary<StructuralSignatures.Signature, TypeDefinition> imported = [];
        readonly Dictionary<ModuleDefinition, ILookup<string, TypeDefinition>> definitions =
            new(ReferenceEqualityComparer.Instance);
        Func<TypeReference, StructuralSignatures.Signature>? signatureOf;
        internal string Architecture => architecture;

        /// <summary>The row-based signature shared by lookups during this read-only layout pass.</summary>
        internal StructuralSignatures.Signature Signature(TypeReference type)
        {
            signatureOf ??= StructuralSignatures.Current.LayoutSnapshot();
            return signatureOf(type);
        }

        internal void AddImported(IEnumerable<TypeDefinition> definitions)
        {
            foreach (TypeDefinition definition in definitions)
                imported.TryAdd(Signature(definition), definition);
        }

        TypeDefinition? ImportedDefinition(TypeReference type) =>
            imported.Count != 0 && type.IsValueType && type is not (TypeSpecification or GenericParameter)
                ? imported.GetValueOrDefault(Signature(type)) : null;

        /// <summary>The type names an admitted layout of another assembly.</summary>
        internal bool IsImported(TypeReference type) => ImportedDefinition(type) is not null;

        /// <summary>The type has a layout table entry: one of this module's aggregates or an imported layout.</summary>
        internal bool IsLayout(TypeReference type) => IsAggregate(type, module) || IsImported(type);

        /// <summary>An imported reference replaced by its selected definition; other types unchanged.</summary>
        internal TypeReference Canonical(TypeReference type) => ImportedDefinition(type) ?? type;

        ILookup<string, TypeDefinition> Definitions(ModuleDefinition owner)
        {
            if (definitions.TryGetValue(owner, out var known)) return known;
            var rows = owner.GetTypes().ToLookup(type => type.FullName, StringComparer.Ordinal);
            definitions.Add(owner, rows);
            return rows;
        }

        /// <summary>A layout named in a generated Lean table must have a unique spelling in its module.</summary>
        internal void RequireEmittableName(TypeReference type)
        {
            if (ValueTuples.Is(type) || Nullables.Is(type)) return;
            var definition = LayoutDefinition(type.GetElementType());
            if (Definitions(definition.Module)[definition.FullName].Skip(1).Any())
                throw new InvalidDataException("Ambiguous layout identity: " + LayoutEvidence.Identity(type));
        }

        internal void Require(ModuleDefinition owner, string requestedArchitecture)
        {
            if ((!ReferenceEquals(module, owner) && PinnedAssemblies.Active?.Contains(owner) != true) ||
                architecture != requestedArchitecture)
                throw new InvalidDataException("Layout context does not match module or architecture.");
        }

        sealed class FieldSet(TypeReference owner)
        {
            internal readonly InstanceField[] Fields = MetadataValidation.Fields(owner);
            internal readonly Dictionary<FieldDefinition, int> InstanceIndices =
                new(ReferenceEqualityComparer.Instance);
            internal readonly Dictionary<FieldDefinition, int> AllIndices = new(ReferenceEqualityComparer.Instance);

            internal void Index(TypeReference owner)
            {
                for (var index = 0; index < Fields.Length; index++)
                    InstanceIndices.TryAdd(Fields[index].Definition, index);
                var all = owner.Resolve().Fields;
                for (var index = 0; index < all.Count; index++) AllIndices.TryAdd(all[index], index);
            }
        }

        FieldSet FieldSnapshot(TypeReference owner)
        {
            if (fields.TryGetValue(owner, out var cached)) return cached;
            var snapshot = new FieldSet(owner);
            snapshot.Index(owner);
            fields.Add(owner, snapshot);
            return snapshot;
        }

        internal InstanceField[] Fields(TypeReference owner) => FieldSnapshot(Canonical(owner)).Fields;

        // Class slots include inherited fields in base-first order, after the CoreLib fields of a System.Exception
        // root. A working module and its original can have identical names but different Cecil field objects.
        (int Count, Dictionary<FieldDefinition, int> Slots) ClassFields(TypeReference owner)
        {
            if (classFields.TryGetValue(owner, out var cached)) return cached;
            var ordered = ObjectTypes.Fields(owner);
            var inherited = ObjectTypes.InheritedSlots(owner);
            var slots = new Dictionary<FieldDefinition, int>(ordered.Length, ReferenceEqualityComparer.Instance);
            for (var index = 0; index < ordered.Length; index++) slots.TryAdd(ordered[index], inherited + index);
            return classFields[owner] = (inherited + ordered.Length, slots);
        }

        internal int ClassFieldCount(TypeReference owner) => ClassFields(owner).Count;

        internal int ClassFieldIndex(TypeReference owner, FieldDefinition field) =>
            ClassFields(owner).Slots.TryGetValue(field, out var slot) ? slot :
                throw new InvalidDataException("Unresolved class instance field: " + owner.FullName + "::" + field.Name);

        internal int FieldIndex(TypeReference owner, FieldDefinition field, bool includeStatic = false)
        {
            var snapshot = FieldSnapshot(Canonical(owner));
            return (includeStatic ? snapshot.AllIndices : snapshot.InstanceIndices).GetValueOrDefault(field, -1);
        }

        internal AggregateInfo AggregateLayout(TypeReference reference)
        {
            var definition = ImportedDefinition(reference);
            reference = definition ?? reference;
            var signature = Signature(reference);
            if (validated.TryGetValue(signature, out var cached)) return cached;
            if (definition is not null || Home(reference, module).Module != module)
            {
                var owner = definition?.Module ?? module;
                var external = MetadataValidation.AggregateLayout(reference, owner, architecture);
                validated.Add(signature, external);
                return external;
            }
            // A new root keeps its own recursion-depth check, even if a child was validated earlier.
            var layout = MetadataValidation.AggregateLayout(reference, module, architecture, new LayoutWalk(Signature),
                Definitions(module));
            validated.Add(signature, layout);
            return layout;
        }

        internal int Size(TypeReference reference) => AggregateLayout(reference).Size;
        internal int FieldSize(TypeReference type) => IsLayout(type)
            ? Size(type) : VectorFieldWidth(type) ?? (Spans.Is(type) ? SpanFieldSize : PrimitiveWidth(type));
        internal int FieldOffset(TypeReference owner, FieldDefinition field) =>
            AggregateLayout(owner).Offsets[field.FullName];
    }

    internal static int Layout(TypeReference reference, ModuleDefinition module, string architecture = "scalar") =>
        AggregateLayout(reference, module, architecture).Size;

    internal static int FieldSize(TypeReference type, ModuleDefinition module, string architecture = "scalar") =>
        IsAggregate(type, module) ? Layout(type, module, architecture)
            : VectorFieldWidth(type) ?? (Spans.Is(type) ? SpanFieldSize : PrimitiveWidth(type));

    /// <summary>Whether <paramref name="type"/> is a struct declaring span fields.</summary>
    internal static bool HoldsSpans(TypeReference type, ModuleDefinition module, string architecture) =>
        IsAggregate(type, module) && AggregateLayout(type, module, architecture).Spans.Count > 0;

    internal static int FieldOffset(TypeReference owner, FieldDefinition field, ModuleDefinition module, string architecture = "scalar") =>
        AggregateLayout(owner, module, architecture).Offsets[field.FullName];

    // Managed layout for primitive, reference-free fields on the admitted 64-bit
    // CoreCLR targets. This is not interop marshalling layout (notably for bool).
    internal static AggregateInfo AggregateLayout(TypeReference reference, ModuleDefinition module, string architecture = "scalar")
    {
        (reference, module) = Home(reference, module);
        var walk = new LayoutWalk(StructuralSignatures.Current.LayoutSnapshot());
        return AggregateLayout(reference, module, architecture, walk,
            module.GetTypes().ToLookup(type => type.FullName, StringComparer.Ordinal));
    }

    // A pinned referenced type is laid out from its own module's definition, never the referencing module.
    // A closed generic struct keeps its arguments, which may name types of any pinned module.
    static (TypeReference Type, ModuleDefinition Module) Home(TypeReference reference, ModuleDefinition module)
    {
        if (reference is GenericInstanceType closed && GenericStructs.Is(closed) && closed.Scope != module &&
            PinnedAssemblies.Active?.ModuleOf(closed.ElementType) is { } owner)
        {
            var definition = LayoutDefinition(closed.ElementType);
            if (definition.Module != owner || !definition.IsValueType || !closed.ElementType.IsValueType)
                throw new InvalidDataException("Unsupported aggregate layout: " + closed.FullName);
            var homed = new GenericInstanceType(definition);
            foreach (var argument in closed.GenericArguments) homed.GenericArguments.Add(argument);
            return (homed, owner);
        }
        return reference is not TypeSpecification && reference.Scope != module &&
            PinnedAssemblies.Active?.ModuleOf(reference) is { } home
            ? (LayoutDefinition(reference), home)
            : (reference, module);
    }

    // Cecil resolves a layout's nominal head; the pinned rows must identify that same declaration.
    static TypeDefinition LayoutDefinition(TypeReference head)
    {
        var definition = head.Resolve() ?? throw new InvalidDataException("Unresolved aggregate: " + head.FullName);
        if (!ReferenceEquals(head, definition) &&
            StructuralSignatures.Current.Type(head) != StructuralSignatures.Current.Type(definition))
            throw new InvalidDataException("Mismatched aggregate definition: " + head.FullName);
        return definition;
    }

    // Each root checks its own nesting depth and shares computed children, including children in another module.
    sealed class LayoutWalk(Func<TypeReference, StructuralSignatures.Signature> signature)
    {
        internal readonly Func<TypeReference, StructuralSignatures.Signature> Signature = signature;
        internal readonly HashSet<StructuralSignatures.Signature> Active = [];
        internal readonly Dictionary<StructuralSignatures.Signature, AggregateInfo> Computed = [];
    }

    // A child in another pinned module shares the root's active set, so a cycle through modules is rejected.
    static AggregateInfo Nested(TypeReference type, ModuleDefinition module, string architecture,
        LayoutWalk walk, ILookup<string, TypeDefinition> definitions)
    {
        var (home, owner) = Home(type, module);
        return owner == module ? AggregateLayout(type, module, architecture, walk, definitions)
            : AggregateLayout(home, owner, architecture, walk,
                owner.GetTypes().ToLookup(definition => definition.FullName, StringComparer.Ordinal));
    }

    static AggregateInfo AggregateLayout(TypeReference reference, ModuleDefinition module, string architecture,
        LayoutWalk walk, ILookup<string, TypeDefinition> definitions)
    {
        if (ValueTuples.Is(reference)) return TupleLayout(reference, module, architecture);
        if (Nullables.Is(reference))
        {
            RuntimeModels.ValidateTypeIdentity(reference, module, architecture);
            return Nullables.Layout(reference);
        }
        var type = LayoutDefinition(reference.GetElementType());
        if (reference is GenericInstanceType closed) GenericStructs.Validate(closed);
        if (reference.Scope != module || type.Module != module || !reference.IsValueType ||
            !type.IsValueType || !RuntimeModels.HasRuntimeValueTypeBase(type) ||
            !(type.IsExplicitLayout || type.IsSequentialLayout) || (type.HasGenericParameters && reference is not GenericInstanceType) ||
            type.ClassSize is < -1 or > 65536 || (type.IsExplicitLayout && type.ClassSize <= 0) ||
            definitions[type.FullName].Count(other => ReferenceEquals(type, other) ||
                StructuralSignatures.Current.Type(type) == StructuralSignatures.Current.Type(other)) != 1)
            throw new InvalidDataException($"Unsupported aggregate layout: {reference.FullName}");

        var inlineLength = InlineArrays.Length(type);
        if (inlineLength is not null && (type.IsExplicitLayout || type.ClassSize > 0 ||
                type.Fields.Count(field => !field.IsStatic) != 1))
            throw new InvalidDataException($"Unsupported aggregate layout: {reference.FullName}");

        var signature = walk.Signature(reference);
        if (walk.Computed.TryGetValue(signature, out var cached)) return cached;
        if (walk.Active.Count >= 128 || !walk.Active.Add(signature))
            throw new InvalidDataException($"Recursive or excessively nested aggregate layout: {reference.FullName}");

        if (reference is GenericInstanceType instance)
            foreach (var argument in instance.GenericArguments)
            {
                if (IsAggregate(argument, module))
                    _ = Nested(argument, module, architecture, walk, definitions);
                else
                {
                    RuntimeModels.ValidateTypeIdentity(argument, module, architecture);
                    _ = VectorFieldWidth(argument) ?? PrimitiveWidth(argument);
                }
            }

        var packing = type.PackingSize;
        if (packing is not (-1 or 0 or 1 or 2 or 4 or 8 or 16 or 32 or 64 or 128))
            throw new InvalidDataException($"Invalid aggregate packing: {reference.FullName}");
        int pack = packing <= 0 ? 64 : packing;
        var fieldCounts = type.Fields.CountBy(field => field.Name, StringComparer.Ordinal).ToDictionary();
        var offsets = new Dictionary<string, int>();
        var end = 0;
        var alignment = 1;
        var byRefLike = IsByRefLike(reference);
        var spans = new List<SpanFieldInfo>();
        foreach (var actual in Fields(reference))
        {
            var field = actual.Definition;
            var fieldType = actual.Type;
            var aggregate = IsAggregate(fieldType, module);
            if (!byRefLike && aggregate && IsByRefLike(fieldType))
                throw new InvalidDataException("Byref-like field in a heap-storable struct: " + field.FullName);
            int? vectorWidth = VectorFieldWidth(fieldType);
            // A byref-like struct may store a span, but never a memory.
            if (Spans.IsMemory(fieldType))
                throw new InvalidDataException(
                    $"Unsupported memory field: {fieldType.FullName} {reference.FullName}::{field.Name}");
            var span = byRefLike && Spans.Is(fieldType)
                ? SpanField(fieldType, module, architecture, reference, field) : null;
            if (fieldType is TypeSpecification && vectorWidth is null && !aggregate && span is null)
                throw new InvalidDataException($"Unsupported field type: {fieldType.FullName}");
            var nested = aggregate ? Nested(fieldType, module, architecture, walk, definitions) : null;
            if (nested is { Spans.Count: > 0 })
                throw new InvalidDataException("Unsupported nested struct with span fields: " + field.FullName);
            int width = nested?.Size ?? vectorWidth ?? (span is null ? PrimitiveWidth(fieldType) : SpanFieldSize);
            if (vectorWidth == 32 && pack > 16 && architecture is not ("x64" or "arm64"))
                throw new InvalidDataException($"Unsupported vector field packing: {field.FullName}");
            if (nested is null) RuntimeModels.ValidateTypeIdentity(fieldType, module, architecture);
            int naturalAlignment = span is not null ? SpanFieldAlignment
                : vectorWidth == 32 && architecture == "arm64" ? 16 : width;
            int fieldAlignment = Math.Min(pack, nested?.Alignment ?? naturalAlignment);
            alignment = Math.Max(alignment, fieldAlignment);
            var offset = type.IsExplicitLayout ? field.Offset : (end + fieldAlignment - 1) / fieldAlignment * fieldAlignment;
            if (offset < 0 || offset > 65536 - width ||
                (type.IsExplicitLayout && offset + width > type.ClassSize) ||
                (type.IsSequentialLayout && field.Offset >= 0) || fieldCounts[field.Name] != 1)
                throw new InvalidDataException($"Invalid field layout: {field.FullName}");
            offsets.Add(field.FullName, offset);
            if (span is not null) spans.Add(span with { Offset = offset });
            end = Math.Max(end, offset + width);
        }

        // An explicit metadata size suppresses final alignment rounding in CoreCLR.
        // A smaller declared size cannot truncate fields; empty value types occupy one byte.
        var size = type.ClassSize > 0 ? Math.Max(end, type.ClassSize) : (end + alignment - 1) / alignment * alignment;
        size = Math.Max(1, size);
        // The span list would describe only the first copy, leaving the others as ordinary bytes.
        if (inlineLength is > 1 && spans.Count != 0)
        {
            throw new InvalidDataException($"Unsupported inline array of spans: {reference.FullName}");
        }
        // An inline array repeats its one field `length` times; Lean derives the same size from inlineLength.
        if (inlineLength is { } length) size = checked(size * length);
        if (size > 65536) throw new InvalidDataException($"Unsupported aggregate size: {reference.FullName}");
        walk.Active.Remove(signature);
        var result = new AggregateInfo(size, alignment, offsets) { Spans = spans };
        walk.Computed.Add(signature, result);
        return result;
    }

    // An explicit layout could overlap the span's reference with other fields, which CoreCLR refuses to load.
    static SpanFieldInfo SpanField(TypeReference fieldType, ModuleDefinition module, string architecture,
        TypeReference owner, FieldDefinition field)
    {
        RuntimeModels.ValidateTypeIdentity(fieldType, module, architecture);
        // A generic owner's layout row is checked against its open field types, which name primitive elements only.
        // Lean gives a span of structs no field type, so every access to such a field would fail its layout check.
        var element = ((GenericInstanceType)fieldType).GenericArguments[0];
        if (owner.Resolve().IsExplicitLayout || Spans.Width(fieldType, architecture) is not int width ||
            IsAggregate(element, module) ||
            owner is GenericInstanceType && element.MetadataType is not (MetadataType.Boolean or MetadataType.Char or
                MetadataType.SByte or MetadataType.Byte or MetadataType.Int16 or MetadataType.UInt16 or
                MetadataType.Int32 or MetadataType.UInt32 or MetadataType.Int64 or MetadataType.UInt64 or
                MetadataType.IntPtr or MetadataType.UIntPtr))
            throw new InvalidDataException(
                $"Unsupported span field: {fieldType.FullName} {owner.FullName}::{field.Name}");
        return new(0, width, Spans.Writable(fieldType));
    }

    // Equal-width primitive fields, where auto layout coincides with sequential placement. CoreCLR rounds an
    // auto-layout value type below the pointer size up to a power of two, and a larger one to a pointer multiple.
    // As a field it aligns to that size capped at the pointer size (MethodTable::GetFieldAlignmentRequirement).
    static AggregateInfo TupleLayout(TypeReference reference, ModuleDefinition module, string architecture)
    {
        RuntimeModels.ValidateTypeIdentity(reference, module, architecture);
        var fields = ValueTuples.Fields(reference);
        var width = PrimitiveWidth(fields[0].Type);
        if (fields.Any(field => PrimitiveWidth(field.Type) != width))
            throw new InvalidDataException($"Unsupported aggregate layout: {reference.FullName} (auto layout reorders fields of different widths)");
        var offsets = fields.Select((field, index) => (field.Definition.FullName, index * width)).ToDictionary();
        var end = fields.Length * width;
        var size = end <= 2 ? end : end <= 4 ? 4 : (end + 7) / 8 * 8;
        return new AggregateInfo(size, Math.Min(size, 8), offsets);
    }

    // `strings` admits System.String: a signature or local root may hold one, a generic argument or element not.
    internal static void Type(TypeReference type, ModuleDefinition module, bool returns = false, string architecture = "scalar",
        bool strings = false)
    {
        if (ManagedPointers.Signature(type) is { } managed)
        {
            ManagedPointers.Validate(managed, module, architecture);
            return;
        }
        if (type is PointerType pointer)
        {
            var element = EnumTypes.Storage(pointer.ElementType);
            if (!IsAggregate(pointer.ElementType, module) && IntegerVectorWidth(pointer.ElementType) is null &&
                (element is TypeSpecification ||
                element.MetadataType is not (MetadataType.SByte or MetadataType.Byte or
                    MetadataType.Int16 or MetadataType.UInt16 or MetadataType.Char or
                    MetadataType.Int32 or MetadataType.UInt32 or
                    MetadataType.Int64 or MetadataType.UInt64 or MetadataType.IntPtr or MetadataType.UIntPtr)))
                throw new InvalidDataException("Unsupported stack-storage pointer element type");
            Type(pointer.ElementType, module, architecture: architecture);
            return;
        }
        if (type is ArrayType array)
        {
            if (ReferenceArrays.Is(array)) return;
            if (Arrays.Of(array) is null)
                throw new InvalidDataException("Unsupported array shape or element type: " + type.FullName);
            Type(array.ElementType, module, architecture: architecture);
            return;
        }
        if (type is ByReferenceType byRef)
        {
            if (ManagedPointers.Signature(byRef.ElementType) is not null)
                throw new InvalidDataException("Unsupported address of managed callable root");
            if (byRef.ElementType is ArrayType)
                throw new InvalidDataException("Unsupported by-reference array root");
            if (Spans.Is(byRef.ElementType))
                throw new InvalidDataException("Unsupported by-reference span: " + type.FullName +
                    "\n  Only `in` and `ref readonly` span parameters are admitted, not span references in " +
                    "locals, returns, fields or external signatures.");
            if (byRef.ElementType is ByReferenceType)
                throw new InvalidDataException("Unsupported nested managed reference");
            if (ObjectTypes.Rooted(byRef.ElementType))
                throw new InvalidDataException("Unsupported by-reference class instance: " + type.FullName +
                    "\n  Object references live in roots without byte storage, so they have no address.");
            Type(byRef.ElementType, module, architecture: architecture);
            return;
        }
        if (ObjectTypes.Candidate(type))
        {
            ObjectTypes.Validate(type);
            return;
        }
        if (strings && ObjectTypes.IsString(type)) return;
        if (ArrayPools.Reference(type) || Lists.Reference(type))
        {
            return;
        }
        type = EnumTypes.Storage(type);
        if (IsAggregate(type, module)) { Layout(type, module, architecture); return; }
        if (!(returns && type.FullName == "System.Void") && type.FullName is not
            ("System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" or "System.Byte" or "System.Boolean" or
            "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char") &&
            !(type is GenericInstanceType && type.FullName.StartsWith("System.Runtime.Intrinsics.Vector", StringComparison.Ordinal) && RuntimeModels.SupportedType(type)) &&
            !Spans.Is(type) && !WideIntegers.Is(type))
            throw new InvalidDataException($"Unsupported type: {type.FullName}");
        RuntimeModels.ValidateTypeIdentity(type, module, architecture);
    }

    /// <summary>A single span field moves as a checked view alongside the ordinary bytes.</summary>
    internal static void Movable(TypeReference type, ModuleDefinition module, string architecture)
    {
        if (IsAggregate(type, module) && AggregateLayout(type, module, architecture).Spans.Count > 1)
            ByValue(type, module, architecture);
    }

    /// <summary>Refuses a struct holding span fields where it would be copied as a value.</summary>
    internal static void ByValue(TypeReference type, ModuleDefinition module, string architecture)
    {
        if (HoldsSpans(type, module, architecture))
            throw new InvalidDataException("Unsupported by-value struct with span fields: " + type.FullName +
                "\n  Its span fields hold managed references, which have no byte encoding; pass it by reference.");
    }

    // An imported local is sized storage whose address is passed on; copying it by value would
    // move external bytes through this assembly's evaluation stack.
    static void ImportedLocal(VariableDefinition local, HashSet<VariableDefinition> copied) =>
        AddressedLocal(local, copied, "Imported aggregate locals are admitted only by address: ");

    // A local whose value cannot be copied may only have its address taken.
    static void AddressedLocal(VariableDefinition local, HashSet<VariableDefinition> copied,
        string refusal = "Structs with span fields are admitted only by address: ")
    {
        if (copied.Contains(local)) throw new InvalidDataException(refusal + local.VariableType.FullName);
    }

    // One pass over the body finds every local loaded or stored by value, so admitting the locals that may
    // only be addressed stays linear in the method's size.
    static HashSet<VariableDefinition> CopiedLocals(MethodDefinition method)
    {
        var variables = method.Body.Variables;
        VariableDefinition? Numbered(int index) => index < variables.Count ? variables[index] : null;
        HashSet<VariableDefinition> copied = [];
        foreach (Instruction instruction in method.Body.Instructions)
            if (instruction.OpCode.Code switch
                {
                    Code.Ldloca or Code.Ldloca_S => null,
                    Code.Ldloc_0 or Code.Stloc_0 => Numbered(0), Code.Ldloc_1 or Code.Stloc_1 => Numbered(1),
                    Code.Ldloc_2 or Code.Stloc_2 => Numbered(2), Code.Ldloc_3 or Code.Stloc_3 => Numbered(3),
                    _ => instruction.Operand as VariableDefinition
                } is { } local)
                copied.Add(local);
        return copied;
    }

    // The slot is a placeholder. No instruction outside a folded interpolation may observe the handler.
    static void HandlerLocal(MethodDefinition method, VariableDefinition local)
    {
        var folded = Interpolations.Analyze(method).Folded;
        foreach (var instruction in method.Body.Instructions)
        {
            var usesLocal = instruction.OpCode.Code is Code.Ldloc_0 or Code.Ldloc_1 or
                Code.Ldloc_2 or Code.Ldloc_3 or Code.Ldloc_S or Code.Ldloc or Code.Stloc_0 or Code.Stloc_1 or
                Code.Stloc_2 or Code.Stloc_3 or Code.Stloc_S or Code.Stloc or Code.Ldloca_S or Code.Ldloca;
            if (usesLocal && !folded.Contains(instruction) && FeatureConstants.Local(instruction) == local.Index)
            {
                throw Interpolations.LocalRefusal(instruction);
            }
        }
    }

    internal sealed record Blocked(MethodDefinition Method, Instruction? At, Exception Error,
        MethodDefinition[] Chain, bool MessageInMethod = true);

    const string OpenGenericMethod = "Unsupported method metadata: open generic method";
    const string OpenGenericMember = "Unsupported method metadata: member of an open generic type";
    // The runtime-async implementation flag, absent from Cecil 0.11.6: such a body returns the awaited result and
    // the runtime builds the declared task, so the translated body would not compute the method's return value.
    const MethodImplAttributes RuntimeAsync = (MethodImplAttributes)0x2000;
    const string RuntimeAsyncMethod = "Unsupported method metadata: runtime-async method\n" +
        "  Its body returns the awaited result, not the declared task.";

    // A qualified name holds a space, so the suggested command line quotes it.
    static string InitializationArgument(string name) => name.Contains(' ') ? $"\"{name}\"" : name;

    // With `blocked`, failures after the selector resolves, the entry's shape included, are recorded
    // and the walk continues past them; without it, the first failure throws. Only profile-reachable
    // code is checked.
    internal static MethodDefinition[] Validate(ModuleDefinition module, string assemblyIdentity, string entrySignature, FeatureProfile profile,
        IReadOnlyCollection<string>? initializedTypes = null, List<Blocked>? blocked = null, ImportResolution? imports = null,
        string[]? typeArguments = null, Func<TypeReference, bool>? importedByref = null,
        List<(Instruction Instruction, object Operand)>? rewrites = null, ResolvedCallSites? callSites = null,
        List<InitializationAssumption>? assumptions = null)
    {
        profile.Validate();
        var initialized = InitializationNames.Resolve(module, initializedTypes);
        foreach (var type in initialized)
            assumptions?.Add(new(type.Module.Assembly.Name.FullName, type.FullName));
        string? Attribute(string name) => module.Assembly.CustomAttributes
            .SingleOrDefault(a => a.AttributeType.FullName == name)?.ConstructorArguments.Single().Value as string;
        if ((module.Assembly.Name.FullName != assemblyIdentity && module.Assembly.Name.Name != assemblyIdentity) ||
            Attribute("System.Runtime.Versioning.TargetFrameworkAttribute") != ".NETCoreApp,Version=v11.0" ||
            // MSBuild configuration names are case-insensitive: `-c release` stamps "release".
            !string.Equals(Attribute("System.Reflection.AssemblyConfigurationAttribute"), "Release",
                StringComparison.OrdinalIgnoreCase) ||
            (module.Attributes & ModuleAttributes.ILOnly) == 0 ||
            (module.Attributes & ModuleAttributes.Required32Bit) != 0)
            throw new InvalidDataException("Unsupported assembly identity, target framework or build configuration");
        var (definition, entryArguments) = ContractMethodMetadata.Resolve(module, entrySignature, typeArguments ?? []);
        MethodDefinition entry;
        Blocked? shape = null;
        try { entry = ContractMethodMetadata.Entry(definition, entryArguments, profile.Architecture).Closed; }
        catch (Exception error) when (blocked is not null)
        {
            // A resolved entry of rejected shape is still analysed from its definition.
            blocked.Add(shape = new(definition, null, error, [definition]));
            entry = definition;
        }
        MethodSpecialization specializations = new(module, profile.Architecture);
        var staticValues = new StaticValues.Context(module);
        // 1 while visiting, 2 once admitted to the walk, 3 when its body could not be analysed.
        Dictionary<MethodDefinition, int> state = [];
        List<MethodDefinition> ordered = [];
        Dictionary<MethodDefinition, MethodDefinition> callers = [];
        Dictionary<MethodDefinition, MethodDefinition[]> reportedChains = [];
        Dictionary<MethodDefinition, List<(MethodDefinition Method, bool Deferred)>> dependencies = [];
        MethodReference[]? addressedMethods = null;
        Dictionary<StructuralSignatures.Signature, MethodDefinition[]> indirectTargets = [];
        // Call sites already reported, or whose callee was not analysed, have no translation to check.
        HashSet<Instruction> skipped = [];
        bool Check(MethodDefinition method, Instruction? at, Action check, bool named = false)
        {
            if (blocked is null)
            {
                if (named) InMethod(method, () => { check(); return 0; });
                else check();
                return true;
            }
            try { check(); return true; }
            catch (Exception error)
            {
                if (!reportedChains.TryGetValue(method, out var chain))
                {
                    var path = new Stack<MethodDefinition>();
                    path.Push(method);
                    while (callers.TryGetValue(path.Peek(), out var caller)) path.Push(caller);
                    chain = path.ToArray();
                    reportedChains.Add(method, chain);
                }
                blocked.Add(new(method, at, error, chain));
                return false;
            }
        }
        // A report names what a failed body analysis leaves unchecked behind it.
        Action Hiding(string hidden, Action analysis) => blocked is null ? analysis : () =>
        {
            try { analysis(); }
            catch (Exception error)
            {
                throw new InvalidDataException($"{error.Message}\n  Not analysed behind it: {hidden}.", error);
            }
        };
        void Visit(MethodDefinition method)
        {
            var pending = new Stack<(MethodDefinition Method, bool Finish, bool Deferred,
                MethodDefinition? Caller)>();
            pending.Push((method, false, false, null));
            while (pending.TryPop(out var item))
            {
                if (item.Finish)
                {
                    state[item.Method] = 2;
                    ordered.Add(item.Method);
                    continue;
                }
                if (state.TryGetValue(item.Method, out var visited))
                {
                    if (visited == 1 && !item.Deferred)
                        throw new InvalidDataException($"Recursive managed dependency: {item.Method.FullName}");
                    continue;
                }
                // Diagnostics use the first traversal path to a method, including shared callees.
                if (blocked is not null && item.Caller is { } caller) callers.Add(item.Method, caller);
                dependencies[item.Method] = [];
                Walk(item.Method);
                if (state[item.Method] == 3) continue;
                pending.Push((item.Method, true, false, item.Caller));
                foreach (var dependency in dependencies[item.Method].AsEnumerable().Reverse())
                    pending.Push((dependency.Method, false, dependency.Deferred,
                        item.Method));
            }
        }
        var selected = module;
        bool Pinned(ModuleDefinition candidate) =>
            candidate == selected || PinnedAssemblies.Active?.Contains(candidate) == true;
        void Walk(MethodDefinition method)
        {
            // A referenced body is validated against its own pinned module's metadata.
            var module = method.Module;
            state[method] = 3;
            // Only a method without a pinned IL body stops the walk; nothing behind it can be analysed.
            if (!Check(method, null, () =>
            {
                if (!Pinned(method.Module))
                    throw new InvalidDataException("Unsupported method metadata: body outside the pinned assemblies");
                if (!method.HasBody || method.IsPInvokeImpl || method.Body.Instructions.Count == 0 ||
                    (method.ImplAttributes & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.ManagedMask |
                        MethodImplAttributes.InternalCall | MethodImplAttributes.ForwardRef)) != 0)
                    throw new InvalidDataException("Unsupported method metadata: no managed IL body");
                if ((method.ImplAttributes & RuntimeAsync) != 0)
                    throw new InvalidDataException(RuntimeAsyncMethod);
            }, named: true)) return;
            // Every other rejection is its own blocker; the body and callees are still analysed.
            void Reject(Func<bool> rejected, string reason) => Check(method, null, () =>
            {
                if (rejected()) throw new InvalidDataException(reason);
            }, named: true);
            Reject(() => method.IsStatic == method.HasThis || method.ExplicitThis ||
                    method.CallingConvention != MethodCallingConvention.Default,
                "Unsupported method metadata: calling convention or this parameter");
            var receiver = MethodSpecialization.DeclaringType(method);
            var classReceiver = method.HasThis && !method.IsStatic && !IsAggregate(receiver, module);
            // A member of an open generic type is reported as one below, not again through its receiver.
            var openMember = method.DeclaringType.HasGenericParameters &&
                MethodSpecialization.OwnerArguments(method).Count == 0;
            Reject(() => classReceiver && !ObjectTypes.Candidate(receiver) && !ObjectTypes.GenericCandidate(receiver),
                "Unsupported class instance method\n" +
                "  Instance methods are admitted on value types and on classes of pinned assemblies only.");
            Check(method, null, () =>
            {
                if (!classReceiver || openMember) return;
                if (ObjectTypes.GenericCandidate(receiver)) ObjectTypes.ValidateGeneric(receiver);
                else if (ObjectTypes.Candidate(receiver)) ObjectTypes.Validate(receiver);
            }, named: true);
            Reject(() => (method.ImplAttributes & MethodImplAttributes.Synchronized) != 0,
                "Unsupported method metadata: synchronized method");
            Reject(() => method.HasGenericParameters,
                OpenGenericMethod);
            Reject(() => openMember, OpenGenericMember);
            Check(method, null, () => ExceptionClauses.Validate(method), named: true);
            Reject(() => method.IsConstructor && method.IsStatic,
                "Unsupported static initialisation: static constructors are never extracted");
            var owner = InitializationNames.Qualified(method.DeclaringType.FullName, method.Module, selected);
            bool hasInitializer = method.DeclaringType.Methods.Any(m => m.IsConstructor && m.IsStatic);
            // A static constructor is already reported as itself, not again through its owner.
            Reject(() => hasInitializer && !StaticInitializers.Unobservable(method.DeclaringType) &&
                    !(method.IsConstructor && method.IsStatic) && !initialized.Contains(method.DeclaringType),
                $"Unsupported static initialisation: {owner} has a static constructor\n" +
                "  It is never extracted. If every caller runs it first, pass " +
                $"--assume-initialized {InitializationArgument(owner)}; " +
                "this records a caller precondition and does not prove it.");
            Check(method, null, () => ModifierTwins.Reject(method), named: true);
            Check(method, null, () =>
            {
                // Reference-type and open generic receivers are reported above; only a closed struct has a layout.
                if (method.HasThis && IsAggregate(receiver, module) && !openMember)
                    Layout(receiver, module, profile.Architecture);
                // A static constructor is already reported as itself.
                if (method.IsConstructor && !method.IsStatic &&
                    (method.Name != ".ctor" || !method.HasThis || method.ReturnType.MetadataType != MetadataType.Void))
                    throw new InvalidDataException($"Unsupported constructor signature: {method.FullName}");
                // Call sites substitute around a modifier, so an open `ref readonly` return has no closed reading.
                if (InReferences.Unwrap(MethodSpecialization.Definition(method).ReturnType) is
                    { ContainsGenericParameter: true })
                    throw new InvalidDataException("Unsupported generic `ref readonly` return: " + method.FullName);
                var returnType = MethodReturns.Runtime(method.ReturnType);
                if (!StaticValues.SingletonGetter(method))
                {
                    Type(returnType, module, returns: true, architecture: profile.Architecture, strings: true);
                }
                Movable(returnType, module, profile.Architecture);
            }, named: true);
            // Signatures precede call admission. Check any lock roots against this method's reached sites below.
            bool hasGate = false;
            bool Gate(TypeReference type)
            {
                if (imports?.Effects?.HasMonitor != true || !MonitorEffects.IsGate(type)) return false;
                hasGate = true;
                return true;
            }
            foreach (ParameterDefinition parameter in method.Parameters)
                Check(method, null, () =>
                {
                    var type = InReferences.Parameter(parameter.ParameterType);
                    if (SpanReferences.Is(type))
                        SpanReferences.ValidateParameter(method, parameter, module, profile.Architecture);
                    else if (InterfaceAssumptions.Opaque(type) || Gate(parameter.ParameterType)) return;
                    else if (type is not ByReferenceType || importedByref?.Invoke(type) != true)
                        Type(type, module, architecture: profile.Architecture, strings: true);
                    Movable(type, module, profile.Architecture);
                }, named: true);
            HashSet<VariableDefinition>? copiedLocals = null;
            foreach (VariableDefinition local in method.Body.Variables)
                Check(method, null, () =>
                {
                    if (Gate(local.VariableType)) return;
                    if (Interpolations.IsHandler(local.VariableType))
                    {
                        HandlerLocal(method, local);
                    }
                    else if (imports?.ValidateLocal(local.VariableType, profile) == true)
                    {
                        ImportedLocal(local, copiedLocals ??= CopiedLocals(method));
                    }
                    else Type(local.VariableType, module, architecture: profile.Architecture, strings: true);
                    if (IsAggregate(local.VariableType, module) &&
                        AggregateLayout(local.VariableType, module, profile.Architecture).Spans.Count > 1)
                        AddressedLocal(local, copiedLocals ??= CopiedLocals(method));
                }, named: true);
            // A bound construction and a folded throw both leave the constructor unvisited.
            var constructorSites = ManagedConstructorPackage.Sites(method, profile);
            HashSet<Instruction> reachable = [];
            TypeTests.Analysis? typeTests = null;
            Throws.Analysis? throws = null;
            const string callees = "this method's calls, callees and instructions";
            if (!Check(method, null,
                    Hiding(callees, () => reachable = Reachability.Analyze(method, profile, constructorSites)),
                    named: true) ||
                !Check(method, null, Hiding(callees,
                    () => (typeTests, throws) = (TypeTests.Analyze(method), Throws.Analyze(method, constructorSites)))))
                return;
            var instructions = new InstructionIndex(method);
            state[method] = 1;
            void Enter(MethodDefinition callee, MethodReference reference, Instruction instruction)
            {
                // Only selected Monitor imports carry System.Object in a call signature.
                if (imports?.Effects?.HasMonitor == true &&
                    callee.Parameters.Any(parameter => MonitorEffects.IsGate(parameter.ParameterType)))
                    throw Call("Unsupported managed Monitor argument", reference, method, instruction,
                        "Pass the lock object directly to Monitor.Enter or Monitor.Exit.");
                var deferred = TailCalls.IsCall(instruction) ||
                    instruction.OpCode.Code is Code.Ldftn or Code.Calli;
                if (state.GetValueOrDefault(callee) == 1 && !deferred)
                    throw Call("Recursive managed dependency", reference, method, instruction);
                dependencies[method].Add((callee, deferred));
            }
            void CallSite(Instruction instruction, MethodReference reference)
            {
                try
                {
                    if (imports?.AdmitAssumed(reference, instruction, profile) == true) return;
                }
                catch (InvalidDataException error) when (Rejections.Of(error) is null)
                {
                    throw Call("Rejected assumed call", reference, method, instruction, error.Message, error);
                }
                if (ArrayPools.CallModel(reference, instruction.OpCode.Code) ||
                    Lists.CallModel(reference, instruction.OpCode.Code))
                {
                    return;
                }
                if (imports is not null && instruction.OpCode.Code == Code.Callvirt)
                {
                    bool assumed;
                    try { assumed = imports.AdmitInterface(reference, instruction, module); }
                    catch (InvalidDataException error) when (Rejections.Of(error) is null)
                    {
                        throw Call("Rejected interface call", reference, method, instruction, error.Message, error);
                    }
                    if (assumed) return;
                }

                if (ObjectTypes.ReceiverCall(instruction))
                {
                    if (VirtualDispatch.Is(instruction))
                    {
                        VirtualDispatch.Entry[] table;
                        try { table = VirtualDispatch.Table(reference); }
                        catch (InvalidDataException error) when (Rejections.Of(error) is null)
                        {
                            throw Call("Unsupported virtual call", reference, method, instruction, error.Message,
                                error);
                        }
                        callSites?.AddVirtual(instruction, table);
                        foreach (var body in table.Select(entry => entry.Body).Distinct())
                            Enter(body, reference, instruction);
                        return;
                    }
                }
                else if (instruction.OpCode.Code == Code.Callvirt ||
                    instruction is { OpCode.Code: Code.Call, Previous.OpCode.Code: Code.Constrained })
                {
                    if (VirtualDispatch.Unresolvable(instruction) is { } reason)
                        throw Call("Unsupported virtual call", reference, method, instruction, reason);
                    var resolved = ConstrainedCalls.Resolve(method, instruction, instructions, profile.Architecture);
                    var implementation = ConstrainedCalls.Specialize(resolved, specializations);
                    callSites?.Add(instruction, implementation);
                    Enter(implementation, reference, instruction);
                    return;
                }
                var pinnedCallee = reference.DeclaringType.Scope is AssemblyNameReference &&
                    PinnedAssemblies.Active?.ModuleOf(reference.DeclaringType) is not null;
                if (!pinnedCallee && reference.DeclaringType.Scope is AssemblyNameReference calleeScope)
                    PinnedAssemblies.Active?.RejectMismatch(calleeScope);
                if (!pinnedCallee && ImportResolution.External(reference, module))
                {
                    if (imports is null)
                        throw Call("External managed dependency", reference, method, instruction,
                            $"Next: supply --import {ScopeName(reference.DeclaringType.Scope)}.leancil.contracts.");
                    try { imports.Admit(method, reference, instruction, profile); }
                    catch (InvalidDataException error) when (Rejections.Of(error) is null)
                    {
                        throw Call("Rejected external call", reference, method, instruction,
                            $"Callee scope: {ScopeName(reference.DeclaringType.Scope)}\n  {error.Message}", error);
                    }
                    return;
                }
                if (reference is GenericInstanceMethod || reference.DeclaringType is GenericInstanceType)
                {
                    // A callvirt reaching here checks a generic class receiver for null and enters a fixed body.
                    if (instruction.OpCode.Code is not (Code.Call or Code.Ldftn or Code.Calli or Code.Newobj) &&
                        !ObjectTypes.ReceiverCall(instruction))
                        throw Call("Unsupported generic constructor call", reference, method, instruction);
                    MethodDefinition specialized;
                    try { specialized = specializations.Instantiate(reference); }
                    catch (InvalidDataException error) when (Rejections.Of(error) is null)
                    {
                        throw Call("Unsupported generic call", reference, method, instruction, error.Message, error);
                    }
                    if (instruction.OpCode.Code == Code.Newobj &&
                        (!specialized.IsConstructor || !specialized.HasThis ||
                         !IsAggregate(MethodSpecialization.DeclaringType(specialized), module)))
                        throw Call("Unsupported generic newobj constructor", reference, method, instruction);
                    rewrites?.Add((instruction, instruction.Operand));
                    instruction.Operand = specialized;
                    callSites?.Add(instruction, specialized);
                    Enter(specialized, reference, instruction);
                    return;
                }
                if (reference.ExplicitThis || reference.CallingConvention != MethodCallingConvention.Default)
                    throw Call("Unsupported call signature", reference, method, instruction,
                        reference.ExplicitThis ? "Explicit this is not supported" : $"Calling convention: {reference.CallingConvention}");
                MethodDefinition callee = reference.Resolve() ??
                    throw Call("Unresolved call", reference, method, instruction, $"Callee scope: {ScopeName(reference.DeclaringType.Scope)}");
                if (!Pinned(callee.Module))
                {
                    var assembly = ScopeName(callee.Module);
                    var referenced = ScopeName(reference.DeclaringType.Scope);
                    throw Call("External managed dependency", reference, method, instruction,
                        $"Callee assembly: {assembly}" + (referenced == assembly ? "" : $" (referenced as {referenced})"));
                }
                if (reference.FullName != callee.FullName)
                    throw Call("Mismatched managed dependency", reference, method, instruction,
                        $"FullName differs from the resolved definition {callee.FullName}");
                if (reference.HasThis != callee.HasThis)
                    throw Call("Mismatched managed dependency", reference, method, instruction,
                        $"HasThis differs (reference {reference.HasThis}, definition {callee.HasThis})");
                if (instruction.OpCode.Code == Code.Newobj && (!callee.IsConstructor || !callee.HasThis ||
                        !IsAggregate(callee.DeclaringType, module) && !ObjectTypes.Candidate(callee.DeclaringType)))
                    throw Call("Unsupported newobj constructor", reference, method, instruction,
                        "newobj must construct a reference-free struct or a class of a pinned assembly");
                callSites?.Add(instruction, callee);
                Enter(callee, reference, instruction);
            }
            // `String.Create` enters the callback its folded delegate names, a body of this module.
            void CallbackSite(Instruction instruction, DelegateCaches.Fold fold)
            {
                if (module != selected)
                    throw new InvalidDataException(
                        "Unsupported String.Create callback in a referenced assembly: " + method.FullName);
                DelegateCaches.Validate(method, fold);
                var target = fold.Target is GenericInstanceMethod || fold.Target.DeclaringType is GenericInstanceType
                    ? specializations.Instantiate(fold.Target)
                    : fold.Target.Resolve() ?? throw Call("Unresolved call", fold.Target, method, instruction);
                callSites?.AddCallback(instruction, target);
                Enter(target, fold.Target, instruction);
            }
            void StaticLoad(Instruction instruction, FieldReference loaded)
            {
                StaticValues.Value value;
                try
                {
                    FieldDefinition field = StaticValues.Field(loaded, module, profile.Architecture);
                    // The array escape and singleton alias checks cover only the selected module.
                    var local = field.Module == selected && module == selected;
                    if (!local && StaticValues.ArrayElementOf(field) is not null)
                    {
                        throw new InvalidDataException("Unsupported referenced static array: " + loaded.FullName);
                    }
                    if (ObjectTypes.GenericCandidate(field.FieldType))
                    {
                        // Caller flow has no kind for the returned object, so only the entry may be a getter.
                        if (!local || method != entry || !StaticValues.SingletonGetter(method))
                        {
                            throw new InvalidDataException($"Unsupported singleton use: {loaded.FullName}");
                        }
                    }
                    else if (!initialized.Contains(field.DeclaringType))
                    {
                        var initialization = InitializationNames.Qualified(
                            field.DeclaringType.FullName, field.Module, selected);
                        throw new InvalidDataException($"Unsupported static field load: {loaded.FullName}\n  " +
                            $"Loading it requires --assume-initialized {InitializationArgument(initialization)}.");
                    }
                    value = staticValues.Resolve(loaded, profile.Architecture);
                    if (value.Opaque && instruction.OpCode.Code == Code.Ldsflda)
                        throw new InvalidDataException($"Unsupported static field address: {loaded.FullName}\n  " +
                            "Its value is not computed by extraction, so only ldsfld of it is supported.");
                    if (value.ArrayElement is not null && instruction.OpCode.Code == Code.Ldsflda)
                        throw new InvalidDataException($"Unsupported static field address: {loaded.FullName}\n  " +
                            "It holds an array, so only ldsfld of it is supported.");
                }
                catch (InvalidDataException error) when (Rejections.Of(error) is null)
                {
                    throw new InvalidDataException($"{error.Message}\n  Site: {instruction}", error);
                }
                if (value.Initializer is { } initializer) Enter(initializer, initializer, instruction);
            }
            var delegates = DelegateCaches.Analyze(method);
            foreach (Instruction instruction in reachable)
            {
                // A folded delegate cache keeps only its target's address, which the call enters.
                if (delegates.Owned.Contains(instruction))
                {
                    continue;
                }
                if (delegates.Calls.TryGetValue(instruction, out var fold))
                {
                    if (!Check(method, instruction, () => CallbackSite(instruction, fold)))
                        skipped.Add(instruction);
                    continue;
                }
                if (instruction.OpCode.Code == Code.Calli && instruction.Operand is Mono.Cecil.CallSite site)
                {
                    Check(method, instruction, () =>
                    {
                        if (module != selected)
                            throw new InvalidDataException(
                                "Unsupported indirect call in a referenced assembly: " + method.FullName);
                        ManagedPointers.Validate(site, module, profile.Architecture);
                        var signature = StructuralSignatures.Current.Callable(site);
                        if (!indirectTargets.TryGetValue(signature, out var targets))
                        {
                            // An open address is reached only through a specialized body's own ldftn. A
                            // closed owner's member signature still spells `!0`, so only the instantiation counts.
                            addressedMethods ??= ManagedPointers.AddressedMethods(module)
                                .Where(target => target.DeclaringType.Scope == module &&
                                    !target.DeclaringType.ContainsGenericParameter &&
                                    !(target is GenericInstanceMethod instance &&
                                        instance.GenericArguments.Any(argument => argument.ContainsGenericParameter)))
                                .ToArray();
                            targets = addressedMethods
                                .Where(target => ManagedPointers.SameSignature(site, ManagedPointers.ReferenceSignature(target)))
                                .Select(target => target is GenericInstanceMethod ||
                                        target.DeclaringType is GenericInstanceType
                                    ? specializations.Instantiate(target) : target.Resolve())
                                .Where(target => target is not null && ManagedPointers.SameSignature(site, target))
                                .Distinct().ToArray()!;
                            indirectTargets.Add(signature, targets);
                        }
                        foreach (var target in targets) CallSite(instruction, target);
                    });
                    continue;
                }
                if (instruction.OpCode.Code == Code.Ldsfld && instruction.Operand is FieldReference platform &&
                    FeatureProfile.PlatformFieldQuery(platform))
                {
                    if (!Check(method, instruction, () => FeatureProfile.PlatformField(platform), named: true))
                        skipped.Add(instruction);
                    continue;
                }
                if (instruction.OpCode.Code == Code.Ldsfld && instruction.Operand is FieldReference empty &&
                    StringModels.EmptyFieldQuery(empty))
                {
                    if (!Check(method, instruction, () => StringModels.EmptyField(empty), named: true))
                    {
                        skipped.Add(instruction);
                    }
                    continue;
                }
                if (StaticValues.IsLoad(instruction) && instruction.Operand is FieldReference loaded)
                {
                    if (!Check(method, instruction, () => StaticLoad(instruction, loaded), named: true))
                        skipped.Add(instruction);
                    continue;
                }
                if (instruction.OpCode.Code is not (Code.Call or Code.Callvirt or Code.Newobj or Code.Ldftn or Code.Ldvirtftn) || instruction.Operand is not MethodReference reference ||
                    constructorSites.Contains(instruction) || throws!.Operands.Contains(instruction) ||
                    Interpolations.Analyze(method).Folded.Contains(instruction))
                    continue;
                if (typeTests!.Operands.Contains(instruction) || typeTests.Results.ContainsKey(instruction))
                {
                    callSites?.AddModel(instruction);
                    continue;
                }
                if (!Check(method, instruction, () =>
                    {
                        if (throws!.Protected.Contains(instruction)) throw Throws.ProtectedRefusal(instruction);
                        // Fold recognition scans the whole body, but only reachable unsupported throws are rejected.
                        if (instruction.OpCode.Code == Code.Newobj && instruction.Next?.OpCode.Code == Code.Throw &&
                            !ThrowsDeclaredClass(reference))
                            throw Call("Unsupported exception constructor", reference, method, instruction,
                                "Use literal or null arguments, a checked interpolation for ArgumentException, " +
                                "or a literal message and a string parameter name in the constructor's order.");
                        if (instruction.OpCode.Code != Code.Newobj && reference.Name == ".ctor" &&
                            Spans.Is(reference.DeclaringType) &&
                            !Spans.ConstructorCalls(method).Contains(instruction))
                            throw Call("Unsupported in-place span constructor", reference, method, instruction, """
                                The receiver must be the address of a local or parameter of the constructed type,
                                  followed by at most three simple argument pushes and no branch target.
                                """);
                        if (ArrayPools.CallModel(reference, instruction.OpCode.Code) ||
                            Lists.CallModel(reference, instruction.OpCode.Code) ||
                            instruction.OpCode.Code == Code.Call &&
                            RuntimeModels.CallModel(reference, profile) ||
                            instruction.OpCode.Code == Code.Newobj &&
                            RuntimeModels.NewobjModel(reference, profile.Architecture) ||
                            GenericMath.TruncatingCall(instruction))
                        {
                            callSites?.AddModel(instruction);
                            return;
                        }
                        RuntimeModels.ValidateCallScope(reference);
                        CallSite(instruction, reference);
                    }))
                    skipped.Add(instruction);
            }
            if (hasGate && imports?.UsesMonitor(method) != true)
                Check(method, null, () => throw new InvalidDataException(
                    "Unsupported type: System.Object requires a selected Monitor call in this method."), named: true);
            // BodyImports.checkUses requires a direct link at every use of an identity linked in this body.
            if (reachable.Count < method.Body.Instructions.Count)
            {
                var linked = imports is { SlotCount: > 0 }
                    ? reachable.Select(imports.Identity).OfType<string>().ToHashSet(StringComparer.Ordinal) : null;
                // Body decoding checks the original MethodSpec before substituting the caller's arguments.
                var original = MethodSpecialization.Definition(method).Body.Instructions;
                foreach (var instruction in method.Body.Instructions)
                    if (!reachable.Contains(instruction) && instruction.Operand is MethodReference target)
                        Check(method, instruction, () =>
                        {
                            var source = (MethodReference)original[instructions.Position(instruction)].Operand;
                            var name = GenericEvidence.UnlinkedExternalName(source);
                            if (name is not null && linked?.Contains(name) == true)
                                throw new InvalidDataException(
                                    $"Unreachable use of an imported member has no call link: {target.FullName}");
                        });
            }
        }
        Visit(entry);
        // One condition is one blocker: keep the more specific of a shape and a walk rejection.
        if (blocked is not null && shape is not null)
        {
            if (shape.Error.Data[ContractMethodMetadata.InstantiationKey] is string && blocked.Any(failure =>
                    failure.Method == definition && failure.Error.Message is OpenGenericMethod or OpenGenericMember))
                blocked.Remove(shape);
            if (shape.Error.Data[ContractMethodMetadata.ModifiedTypeKey] is string modified)
                blocked.RemoveAll(failure => failure.Method == definition && failure.At is null &&
                    failure.Error.Message == "Unsupported type: " + modified);
        }
        ordered.Reverse();
        // Validate the reachable operands and targets before emitting the method evidence.
        var methods = ordered.ToArray();
        // Proofs bind methods by unscoped signature, so one signature must name one assembly's body.
        foreach (var group in methods.GroupBy(method => method.FullName, StringComparer.Ordinal))
            if (group.Select(method => method.Module).Distinct().Skip(1).Any())
                Check(group.First(), null, () => throw new InvalidDataException(
                    $"Ambiguous method signature across pinned assemblies: {group.Key}\n  " +
                    string.Join(", ", group.Select(method => method.Module.Assembly.Name.FullName).Distinct())));
        var methodIndices = methods.Select((method, index) => (method, index))
            .ToDictionary(pair => pair.method, pair => pair.index);
        var constrainedTargets = new ConstrainedCalls.TargetIndex(methods);
        var layoutContext = new LayoutContext(module, profile.Architecture);
        var boundConstructors = ManagedConstructorPackage.Bound(methods, profile, imports?.SlotCount ?? 0);
        foreach (var method in methods)
        {
            var constructorSites = boundConstructors(method);
            NativeOperands.Certificate? nativeOperands = null;
            Dictionary<int, int>? parameterHomes = null;
            HashSet<Instruction>? reachable = null;
            if (!Check(method, null, Hiding("this method's instruction translations", () =>
                {
                    reachable = Reachability.Analyze(method, profile, constructorSites);
                    nativeOperands = NativeOperands.Certify(method, reachable, profile, constructorSites,
                        imports?.UsesMonitor(method) == true);
                    parameterHomes = ParameterStorage.IndexHomes(ParameterStorage.Analyze(method, reachable), method.Body.Variables.Count);
                }), named: true))
                continue;
            var admission = new InstructionAdmission(method, profile, methodIndices, constrainedTargets,
                layoutContext, imports, nativeOperands!, parameterHomes!, constructorSites);
            var carriesException = constructorSites?.Any(site => site.OpCode.Code == Code.Call) == true;
            if (!carriesException)
                Check(method, null, () => ExceptionLineageCarried(method, null), named: true);
            foreach (var instruction in reachable!)
                if (!skipped.Contains(instruction))
                    Check(method, instruction, () =>
                    {
                        if (!carriesException) ExceptionLineageCarried(method, instruction);
                        admission.Check(instruction);
                    }, named: true);
            Check(method, null, () => MemoryFlow.Validate(method), named: true);
        }
        return methods;
    }
}
