using System.Buffers.Binary;
using System.Collections.Frozen;
using System.Globalization;
using System.Reflection.Metadata.Ecma335;
using System.Text;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

/// <summary>The head kind of a scoped atom, as Lean's <c>HeadKind</c> states it; <c>None</c> for a type that is
/// not an atom.</summary>
internal enum TypeHead { None, Value, Class, Interface }

internal static class TypeHeads
{
    internal static string ToLean(this TypeHead head) => head switch
    {
        TypeHead.Value => ".valueType",
        TypeHead.Class => ".classType",
        TypeHead.Interface => ".interfaceType",
        _ => throw new ArgumentOutOfRangeException(nameof(head)),
    };
}

// Read original definitions from a separate, untouched module over the same assembly
// bytes. The call-graph walk rewrites call operands in the working module.
internal sealed class GenericEvidence(PinnedAssemblies? pinned, LayoutEvidence layouts,
    ImportResolution? imports = null, string assemblyTable = "assemblies", bool packagePins = false)
{
    // A package's bodies also pin CoreLib, whose rows the bound callers and appended definitions carry.
    readonly string pinTable = packagePins ? "assemblies" : assemblyTable;
    // Closed instantiations share their definition's bytes; the first method to use a body names them.
    internal ExternalIdentityEvidence ExternalIdentities { get; } = new();
    readonly MetadataSlices? metadata = pinned is null ? null : new(pinned);
    readonly Dictionary<(MethodReference Member, bool Monitor), string> declaredSignatures = new();
    readonly List<TypeReference> statedTypes = [];
    readonly HashSet<Instruction> unlinkedInterfaces = [];
    readonly Dictionary<AssemblyName, UnboundOperand> unlinkedOwners = [];
    int platformAt;
    int methodParameterCount;
    // Closed type operands are shared by the decoder, template descriptors and proof outlines.
    readonly Dictionary<Instruction, string> closedTypes = [];

    // Type serialization needs no method bodies; only method and dispatch evidence read originals.
    PinnedAssemblies Pinned => pinned ??
        throw new InvalidOperationException("Method evidence requires the pinned assemblies.");

    ModuleDefinition Original(ModuleDefinition module) => Pinned.Original(module);

    /// <summary>The Lean string literal of <paramref name="value"/>.</summary>
    internal static string Quote(string value) => IdentityText.Quote(value);
    static string Bool(bool value) => value.ToString().ToLowerInvariant();
    static string List(IEnumerable<string> entries) => "[" + string.Join(", ", entries) + "]";

    /// <summary>The Lean term of a type's assembly scope; a platform scope is the named string the decoder
    /// writes, so evidence and a decoded method spell the same scope with the same term.</summary>
    internal static string Scope(TypeReference type) => Scope(LayoutEvidence.Scope(type));

    /// <summary>The platform assembly scopes the Lean library names, with the term of each.</summary>
    static readonly (string Assembly, string Term)[] NamedScopes =
    [
        (TypeTests.RuntimeScope, "Extraction.runtimeScope"),
        (PlatformAssemblies.SystemRuntimeIntrinsics.ToDisplay(), "Extraction.intrinsicsScope"),
        (PlatformAssemblies.SystemMemory.ToDisplay(), "Extraction.spanMemoryScope"),
        (PlatformAssemblies.SystemCollections.ToDisplay(), "Extraction.collectionsScope"),
    ];

    internal static string ScopeTerm(string assembly) => Scope(assembly);

    static string Scope(string assembly) =>
        NamedScopes.FirstOrDefault(scope => scope.Assembly == assembly).Term ?? Quote(assembly);

    /// <summary>The term <c>.primitive .int32</c> of a primitive the runtime assembly defines, or null for any
    /// other type. Lean refuses the runtime-scope atom of a primitive's name, so this is the only form.</summary>
    internal static string? RuntimePrimitive(TypeReference type) =>
        type is not (TypeSpecification or GenericParameter) && type.DeclaringType is null &&
        PrimitiveType.OfElementType(type.MetadataType) is { } primitive &&
        type.Namespace == "System" && type.Name == primitive.Name &&
        LayoutEvidence.Scope(type) == TypeTests.RuntimeScope ? $".primitive {primitive.ToLean()}" : null;

    internal string Type(TypeReference type) => Type(type, false);

    /// <summary>The type expression naming a class instance type, as field operations carry it.</summary>
    internal static string ObjectType(TypeReference type) => $".object {Scope(type)} {ClassName(type)}";

    // Signature element types synthesized by Cecil have no row. The checker compares their platform columns.
    internal static string ClassName(TypeReference type)
    {
        var levels = type.MetadataToken.RID != 0 && PinnedAssemblies.Active is { } pins
            ? TypeLevel.Levels(type, pins.IdentityMetadata(type.Module))
            : SignatureLevels(type);
        var names = new List<string>();
        foreach (var level in levels)
        {
            if (level.Namespace.Text is not { } space ||
                level.Name.Text is not { } simple ||
                space.Contains('/') || simple.Contains('.') || simple.Contains('/'))
                return $"⟨{List(levels.Select(row => row.ToLean()))}⟩";
            names.Add(space.Length == 0 ? simple : space + "." + simple);
        }
        return Quote(string.Join("/", names));
    }

    static System.Collections.Immutable.ImmutableArray<TypeLevel> SignatureLevels(TypeReference type)
    {
        var levels = new Stack<TypeLevel>();
        for (TypeReference? level = type; level is not null; level = level.DeclaringType)
            levels.Push(new(MetadataName.OfText(level.Namespace), MetadataName.OfText(level.Name)));
        return [.. levels];
    }

    // The kernel sees an `in` reference as the reference it is; the extractor compares the modifier exactly.
    string Parameter(TypeReference type, bool monitor = false) =>
        monitor && MonitorEffects.IsGate(type) ? ObjectType(type) : Type(InReferences.Parameter(type));

    // The kernel sees an `init` accessor as the void method it is and a closed `ref readonly` return as the
    // reference it is; the signature string keeps the modifier.
    static TypeReference Returned(MethodReference reference) =>
        MethodReturns.Runtime(CallReturnType.Resolve(reference));

    string Type(TypeReference type, bool preserveGeneric, bool declared = false)
        => RenderType(type, preserveGeneric, declared, methodParameterCount, layouts);

    // Callable identities name closed aggregates independently of any extraction's layout-table order.
    internal static string CallableArgument(TypeReference type) => RenderType(type, false, false, 0, null);

    static string RenderType(TypeReference type, bool preserveGeneric, bool declared, int methodParameterCount,
        LayoutEvidence? layouts)
    {
        string Nested(TypeReference element) => RenderType(element, false, declared, methodParameterCount, layouts);
        string? Aggregate(bool localOnly = false)
        {
            if (layouts is null)
                return MetadataValidation.IsAggregate(type, type.Module)
                    ? $".aggregate {Quote(LayoutEvidence.Identity(type))} 0" : null;
            var index = layouts.Index(type);
            return index >= 0 && (!localOnly || !layouts.Metadata.IsImported(type))
                ? $".aggregate {layouts.IdentityTerm(index)} {index}" : null;
        }
        if (declared && type is IModifierType modifier)
        {
            var required = Bool(type is RequiredModifierType);
            var name = Quote(modifier.ModifierType.FullName);
            return $".modified {required} {Scope(modifier.ModifierType)} {name} ({Nested(modifier.ElementType)})";
        }
        if (type is FunctionPointerType callable)
        {
            var parameters = ".void";
            foreach (var argument in callable.Parameters.Reverse())
                parameters = $".signatureParameter ({Nested(argument.ParameterType)}) ({parameters})";
            return $"""
                .functionPointer ({Nested(callable.ReturnType)}) ({parameters})
                {(int)callable.CallingConvention} {Bool(callable.HasThis)} {Bool(callable.ExplicitThis)}
                """.ReplaceLineEndings(" ");
        }
        if (type is GenericParameter parameter)
        {
            var ownerParameter = parameter.Type == GenericParameterType.Type;
            if (declared && ownerParameter) return $".ownerParameter {parameter.Position}";
            var offset = ownerParameter ? methodParameterCount : 0;
            return $".parameter {parameter.Position + offset}";
        }
        if (type is ByReferenceType byRef) return $".byref ({Nested(byRef.ElementType)})";
        // An element class outside the model is named as an object, as the array's reference slots hold it.
        if (type is ArrayType { IsVector: true } array)
        {
            var element = ReferenceArrays.Is(array) ? ObjectType(array.ElementType) : Nested(array.ElementType);
            return $".array ({element})";
        }
        if (type is PointerType pointer) return $".pointer ({Nested(pointer.ElementType)})";
        if (ValueTuples.Is(type) && Aggregate() is { } tuple) return tuple;
        if (type is GenericInstanceType generic)
        {
            if (!preserveGeneric && (GenericStructs.Is(type) || Nullables.Is(type)) && Aggregate() is { } aggregate)
                return aggregate;
            var result = $"{Head(generic)} {Scope(generic.ElementType)} {ClassName(generic.ElementType)}";
            foreach (var argument in generic.GenericArguments) result = $".apply ({result}) ({Nested(argument)})";
            return result;
        }
        if (type.FullName == "System.Void") return ".void";
        if (EnumTypes.IsEnum(type))
        {
            return $".enum {EnumTypes.Identity(type).ToLean()} {EnumTypes.StorageLean(type)}";
        }
        if (ObjectTypes.Reference(type)) return ObjectType(type);
        return Aggregate(localOnly: true) ?? RuntimePrimitive(type) ?? Atom(type);
    }

    /// <summary>The scoped atom of a named type, with the head kind its definition states, or the Cecil
    /// spelling of a modified type, which Lean compares with the modifiers it reads.</summary>
    internal static string Atom(TypeReference type) => type is IModifierType
        ? $".spelledModified {Scope(type)} {Quote(type.FullName)}"
        : $".atom {Scope(type)} {Quote(type.FullName)} {HeadKind(type).ToLean()}";

    /// <summary>The head kind of a named type: its definition's kind when a pinned, platform or verified import
    /// assembly defines it, otherwise the value-or-class marker its signature carries.</summary>
    internal static TypeHead HeadKind(TypeReference type) => Definition(type) switch
    {
        { IsInterface: true } => TypeHead.Interface,
        { IsValueType: true } => TypeHead.Value,
        { } => TypeHead.Class,
        null => type.IsValueType ? TypeHead.Value : TypeHead.Class,
    };

    // An unpinned assembly is read only from a verified import; Lean compares an imported owner's head with its
    // typed export. Lean refuses any other unpinned atom whatever its head, as no platform entry names it.
    static TypeDefinition? Definition(TypeReference type) =>
        type.Scope is AssemblyNameReference name && PinnedAssemblies.Active is { } pins && !pins.Resolves(name)
            ? pins.ImportedDefinition(type) : type.Resolve();

    // The head says whether the instances are values or references, as the signature's marker does.
    static string Head(GenericInstanceType generic) =>
        generic.ElementType.IsValueType ? ".constructor" : ".objectConstructor";

    // Signatures name an imported layout by scoped atom, as the import boundary requires; only a
    // local declaration binds it to the table entry that sizes its storage.
    string LocalType(TypeReference type)
    {
        if (!layouts.Metadata.IsImported(type)) return Type(type);
        int index = layouts.Index(type);
        if (index < 0) throw new InvalidDataException($"Missing imported layout for {type.FullName}");
        return $".aggregate {layouts.IdentityTerm(index)} {index}";
    }

    // The member in the untouched body retains its blob even when the call graph specializes its operand.
    string DeclaredSignature(MethodReference original, bool monitor)
    {
        var member = original.GetElementMethod();
        if (declaredSignatures.TryGetValue((member, monitor), out var signature)) return signature;
        var convention = (byte)member.CallingConvention |
            (member.HasThis ? 0x20 : 0) | (member.ExplicitThis ? 0x40 : 0);
        string DeclaredType(TypeReference type) =>
            monitor && MonitorEffects.IsGate(type) ? ObjectType(type) : Type(type, true, true);
        signature = $$"""
            { convention := {{convention}}, returnType := {{DeclaredType(member.ReturnType)}},
            parameters := {{List(member.Parameters.Select(parameter => DeclaredType(parameter.ParameterType)))}} }
            """.ReplaceLineEndings(" ");
        declaredSignatures.Add((member, monitor), signature);
        return signature;
    }

    string Call(MethodReference reference, MethodReference original, Instruction instruction,
        IReadOnlySet<Instruction> reachable, bool monitor)
    {
        var (method, name, owners, extracted, typeArguments) = MethodOperand(reference, instruction, monitor);
        var definition = reference is GenericInstanceMethod generic ? generic.ElementMethod : reference;
        var resolved = extracted ? definition.Resolve() ??
            throw new InvalidDataException("Unresolved pinned method: " + definition.FullName) : null;
        var slot = InstructionPrefixes.IsStaticVirtualSlot(resolved) ? "staticVirtualInterfaceSlot := true, " : "";
        bool live = reachable.Contains(instruction);
        var target = extracted
            ? $".managed {resolved!.MetadataToken.ToUInt32()}"
            : ".external " + ExternalIdentities.Reference(imports?.Identity(instruction) ??
                ExternalName(reference, live), live);
        return $$"""
            { method := {{method.ToLean()}}, name := {{Quote(name)}}, target := {{target}},
            typeArguments := {{typeArguments}}, ownerArgumentCount := {{owners}},
            {{slot}}parameterCount := {{reference.Parameters.Count}},
            returnsValue := {{Bool(Returned(reference).FullName != "System.Void")}},
            declared := {{DeclaredSignature(original, monitor)}} }
            """.ReplaceLineEndings(" ");
    }

    /// <summary>
    /// The typed method a call operand names, its name as text, the number of its owner's type arguments, whether its
    /// callee is extracted, and the Lean list of its type arguments, method arguments first.
    /// </summary>
    (MethodRef Method, string Name, int Owners, bool Extracted, string TypeArguments) MethodOperand(
        MethodReference reference, Instruction instruction, bool monitor)
    {
        var definition = reference is GenericInstanceMethod generic ? generic.ElementMethod : reference;
        var arguments = reference is GenericInstanceMethod instance ? instance.GenericArguments.ToArray() :
            reference is MethodDefinition specialized ? MethodSpecialization.Arguments(specialized).ToArray() : [];
        var extracted = ManagedTarget(definition);
        var owners = !extracted ? [] :
            reference.DeclaringType is GenericInstanceType owner
            ? owner.GenericArguments.ToArray() : reference is MethodDefinition closed
                ? MethodSpecialization.OwnerArguments(closed).ToArray() : [];
        if (reference is not MethodDefinition) arguments = [.. arguments, .. owners];
        TypeReference declaringType = definition.DeclaringType;
        if (reference is MethodDefinition && owners.Length != 0)
        {
            var closedOwner = new GenericInstanceType(declaringType);
            foreach (var argument in owners) closedOwner.GenericArguments.Add(argument);
            declaringType = closedOwner;
        }
        var resolved = extracted ? definition.Resolve() : null;
        var name = resolved is null ? definition.Name :
            ((MethodDefinition)Original(resolved.Module).LookupToken(resolved.MetadataToken)).Name;
        var genericArity = (reference is MethodDefinition own ? MethodSpecialization.Definition(own) : definition)
            .GenericParameters.Count;
        // A cross-module MemberRef and its MethodDef can use different core assemblies for primitive elements.
        var signature = reference;
        if (resolved is not null && resolved.Module != reference.Module && genericArity == 0 && owners.Length == 0)
        {
            signature = resolved;
            declaringType = resolved.DeclaringType;
        }
        // Without a slot the decoder checks the owner against the platform interface, not the receiver object.
        var ownerType = unlinkedInterfaces.Contains(instruction)
            ? $".atom {Scope(declaringType)} {Quote(declaringType.FullName)} .interfaceType"
            : Type(declaringType, true);
        var typeArguments = List(arguments.Select(Type));
        var returnType = Type(Returned(signature));
        ValueList<string> parameters =
            [.. CallReturnType.Parameters(signature).Select(type => Parameter(type, monitor))];
        ValueList<string> methodArguments = [.. arguments[..^owners.Length].Select(Type)];
        return (new(ownerType, MetadataName.OfText(name), reference.HasThis, genericArity, returnType, parameters,
            methodArguments), name, owners.Length, extracted, typeArguments);
    }

    // A pinned referenced callee is extracted like a same-assembly one, so its call is managed.
    static bool ManagedTarget(MethodReference definition) => definition.DeclaringType.Scope is ModuleDefinition ||
        PinnedAssemblies.Active?.ModuleOf(definition.DeclaringType) is not null;

    static string ExternalName(MethodReference reference, bool live)
    {
        if (!live && reference.DeclaringType.Scope is AssemblyNameReference scope &&
            PinnedAssemblies.Active is { } pins && !pins.IsPlatform(scope))
        {
            pins.RejectMismatch(scope);
            if (reference is GenericInstanceMethod generic) return ContractMethodMetadata.UnlinkedIdentity(generic);
        }
        var definition = reference.GetElementMethod();
        return LayoutEvidence.Scope(definition.DeclaringType) + "::" + ExternalSignature(definition);
    }

    /// <summary>The external identity emitted without a call link, or null for a managed operand.</summary>
    internal static string? UnlinkedExternalName(MethodReference target)
    {
        return ManagedTarget(target.GetElementMethod()) ? null : ExternalName(target, live: false);
    }

    // An open owner spells caller parameters by position, so the certificate can instantiate it;
    // closed owners keep Cecil's spelling byte for byte.
    static string ExternalSignature(MethodReference definition)
    {
        var owner = definition.DeclaringType;
        if (!owner.ContainsGenericParameter) return definition.FullName;
        var named = definition.ReturnType.FullName + " " + owner.FullName + "::";
        if (!definition.FullName.StartsWith(named, StringComparison.Ordinal))
            throw new InvalidDataException("Unexpected external call signature: " + definition.FullName);
        return definition.ReturnType.FullName + " " + OwnerSpelling(owner) + "::" +
            definition.FullName[named.Length..];
    }

    // Matches the certificate's owner spelling: `!!n` method and `!n` declaring-type parameters.
    static string OwnerSpelling(TypeReference type) => type switch
    {
        GenericParameter parameter => (parameter.Type == GenericParameterType.Method ? "!!" : "!") +
            parameter.Position.ToString(CultureInfo.InvariantCulture),
        GenericInstanceType generic => generic.ElementType.FullName + "<" +
            string.Join(",", generic.GenericArguments.Select(OwnerSpelling)) + ">",
        _ => type.FullName
    };

    /// <summary>The method and instruction of a metadata operand the decoder cannot bind.</summary>
    internal sealed record UnboundOperand(MethodDefinition Method, Instruction At)
    {
        internal InvalidDataException Error(string reason)
        {
            var error = new InvalidDataException($"IL_{At.Offset:x4}: {reason}");
            error.Data[typeof(UnboundOperand)] = this;
            return error;
        }
    }

    // Only the owner can be opaque. Signature types still need the definitions read by the decoder.
    bool DescribedSignatureType(TypeReference type, bool directParameter = false)
    {
        if (type is GenericParameter) return false;
        // A function pointer has no element type. MetadataSlices rejects its signature separately.
        if (type is FunctionPointerType) return true;
        if (type is GenericInstanceType instance &&
            instance.GenericArguments.Any(argument => !DescribedSignatureType(argument)))
            return false;
        if (type is TypeSpecification specification) return DescribedSignatureType(specification.ElementType);
        if (type.Scope is not AssemblyNameReference scope || Pinned.Resolves(scope)) return true;
        if (directParameter && InterfaceAssumptions.Opaque(type)) return true;
        if (!type.IsValueType || imports is null) return false;
        var identity = LayoutEvidence.Identity(type);
        return imports.Bindings.Any(binding => binding.PublishedLayouts.Any(layout => layout.Identity == identity));
    }

    void CheckUnlinkedMember(MethodReference target, UnboundOperand operand)
    {
        if (target.HasThis || target.ExplicitThis || target.CallingConvention != MethodCallingConvention.Default ||
            target.HasGenericParameters || target.DeclaringType is TypeSpecification)
            throw operand.Error($"Unsupported unreachable external member: {target.FullName}\n" +
                "  Supply a pinned reference for the declaring type or use an ordinary static member.");
        if (!DescribedSignatureType(target.ReturnType) ||
            target.Parameters.Any(parameter => !DescribedSignatureType(parameter.ParameterType, directParameter: true)))
            throw operand.Error($"Unresolved type in unreachable external signature: {target.FullName}\n" +
                "  Supply a pinned reference for the parameter or return type.");
    }

    // An unreachable call has no import slot. Its token must still describe a checkable member.
    void CheckUnlinkedCalls(MethodDefinition method, IReadOnlySet<Instruction> reachable)
    {
        if (reachable.Count == method.Body.Instructions.Count) return;
        foreach (var site in method.Body.Instructions)
        {
            if (reachable.Contains(site) || site.Operand is not MethodReference target ||
                target.DeclaringType.Scope is not AssemblyNameReference scope ||
                ManagedTarget(target) || Pinned.IsPlatform(scope)) continue;
            var operand = new UnboundOperand(method, site);
            if (!InterfaceAssumptions.Opaque(target.DeclaringType))
            {
                if (site.OpCode.Code == Code.Callvirt)
                    throw operand.Error($"Unreachable callvirt has no receiver definition: {target.FullName}\n" +
                        $"  Supply a pinned reference or an interface assumption for its owner in {scope.FullName}.");
                if (target is not GenericInstanceMethod) CheckUnlinkedMember(target, operand);
                unlinkedOwners.TryAdd(ReferencedAssembly(scope, target.DeclaringType.Module), operand);
                continue;
            }
            try { ExternalEffects.CheckedTarget(target, site, instance: true); }
            catch (InvalidDataException)
            {
                throw operand.Error($"Unsupported unreachable interface call: {target.FullName}\n" +
                    "  Expected an unprefixed callvirt to a nongeneric instance member with integer parameters " +
                    "and an integer or void result.");
            }
            unlinkedInterfaces.Add(site);
        }
    }

    /// <summary>
    /// The declaring type, model index, held type and static flag of a field operand, which the raw operand and the
    /// typed field reference both state.
    /// </summary>
    (string Owner, int Index, string Held, bool IsStatic) FieldOperand(MethodDefinition method,
        Instruction instruction, FieldReference field)
    {
        var isStatic = instruction.OpCode.Code is Code.Ldsfld or Code.Stsfld or Code.Ldsflda or Code.Ldtoken;
        var index = 0;
        // A field signature's `!n` is the declaring type's parameter: the declaring instance's argument.
        var fieldType = field.FieldType.ContainsGenericParameter &&
            field.DeclaringType is GenericInstanceType instance
            ? GenericStructs.Substitute((field.Resolve() ?? throw new InvalidDataException(
                "Unresolved generic field: " + field.FullName)).FieldType, instance) : field.FieldType;
        if (Carried(field))
        {
            var resolved = field.Resolve();
            if (resolved is null || resolved.IsStatic != isStatic)
                throw new InvalidDataException($"Field does not match {instruction.OpCode.Name}: {field.FullName}");
            index = layouts.Metadata.FieldIndex(field.DeclaringType, resolved, isStatic);
            if (!isStatic) fieldType = layouts.Metadata.Fields(field.DeclaringType)[index].Type;
            // A class field's index counts its bases' fields first, as its model slot does.
            if (!isStatic && ObjectTypes.Is(field.DeclaringType))
                index = layouts.Metadata.ClassFieldIndex(field.DeclaringType, resolved);
        }
        else if (!isStatic && ValueTuples.Is(field.DeclaringType))
        {
            // Tuple fields are typed by the instance's arguments, not the definition's T1/T2.
            var fields = layouts.Metadata.Fields(field.DeclaringType);
            index = layouts.Metadata.FieldIndex(field.DeclaringType, field.Resolve());
            if (index < 0) throw new InvalidDataException("Unresolved tuple field: " + field.FullName);
            fieldType = fields[index].Type;
        }
        // Lean refuses such an operand at every pc, reachable or not, so the access is a stated blocker.
        else if (!(instruction.OpCode.Code == Code.Ldsfld &&
            (FeatureProfile.PlatformField(field) is not null || StringModels.EmptyField(field))))
            throw new UnboundOperand(method, instruction).Error($"Unsupported field access: {field.FullName}\n" +
                "  Its owner has no carried definition, so no metadata row gives the field's position.");
        // A class field of a type outside the model holds an object reference like an admitted one.
        var heldType = !isStatic && ObjectTypes.Is(field.DeclaringType) && ObjectTypes.Opaque(fieldType) &&
            fieldType is not GenericInstanceType ? ObjectType(fieldType) :
            Type(fieldType, preserveGeneric: false, declared: isStatic && field.FieldType is RequiredModifierType);
        return (Type(field.DeclaringType), index, heldType, isStatic);
    }

    // A carried slice defines the field: its owner is in the method's module or a pinned assembly.
    static bool Carried(FieldReference field) => field.DeclaringType.Scope is ModuleDefinition ||
        PinnedAssemblies.Active?.ModuleOf(field.DeclaringType) is not null;

    // The static accesses whose field a carried row defines, which the Lean decoder records by instruction index.
    static bool BoundStatic(Instruction instruction) =>
        instruction.OpCode.Code is Code.Ldsfld or Code.Stsfld or Code.Ldsflda or Code.Ldtoken &&
        instruction.Operand is FieldReference field && Carried(field);

    /// <summary>
    /// The typed reference of the field operand at <paramref name="pc"/> in <paramref name="method"/>, the owner,
    /// index and held type its raw operand states and the name of the row the original body's token names.
    /// </summary>
    internal FieldRef FieldReferenceOf(MethodDefinition method, int pc)
    {
        methodParameterCount = method.GenericParameters.Count;
        var instruction = method.Body.Instructions[pc];
        var (owner, index, held, _) = FieldOperand(method, instruction, (FieldReference)instruction.Operand);
        return new(owner, index, held, FieldName(method, pc));
    }

    /// <summary>
    /// The name of the Field or MemberRef row the field operand at <paramref name="pc"/> names in the image of
    /// <paramref name="method"/>'s definition; the metadata check spells the operand's name against it.
    /// </summary>
    MetadataName FieldName(MethodDefinition method, int pc)
    {
        // A specialization's operands are references without a token; its definition's body holds the token.
        var original = (MethodDefinition)Original(method.Module).LookupToken(method.MetadataToken);
        var field = (FieldReference)original.Body.Instructions[pc].Operand;
        var image = Pinned.Metadata(original.Module);
        var token = field.MetadataToken;
        if (token.RID == 0)
            throw new InvalidDataException("Field operand without a metadata row: " + field.FullName);
        return token.TokenType switch
        {
            TokenType.Field => IdentityRows.Name(image,
                image.Reader.GetFieldDefinition(MetadataTokens.FieldDefinitionHandle((int)token.RID)).Name),
            TokenType.MemberRef => IdentityRows.Name(image,
                image.Reader.GetMemberReference(MetadataTokens.MemberReferenceHandle((int)token.RID)).Name),
            _ => throw new InvalidDataException("Field operand without a Field or MemberRef row: " + field.FullName)
        };
    }

    // An element class outside the model is named as an object, as the array's reference slots hold it.
    string ArrayElement(TypeReference type) => ReferenceArrays.Element(type) ? ObjectType(type) : Type(type);

    string Operand(MethodDefinition method, InstructionIndex instructions, Instruction instruction,
        Instruction original, MethodDefinition admitted, Instruction admittedInstruction,
        IReadOnlySet<Instruction> reachable, Dictionary<Instruction, string>? typeOperands = null)
    {
        switch (instruction.Operand)
        {
            case null: return ".none";
            case Instruction target: return $".target {instructions.Position(target)}";
            case Instruction[] targets:
                return $".targets {List(targets.Select(target =>
                    instructions.Position(target).ToString(CultureInfo.InvariantCulture)))}";
            case ParameterDefinition parameter:
                var argument = parameter.Index < 0 && method.HasThis ? 0 : parameter.Index + (method.HasThis ? 1 : 0);
                if (argument < 0) throw new InvalidDataException("Invalid raw argument index");
                return $".argument {argument}";
            case VariableDefinition local: return $".local {local.Index}";
            case TypeReference type:
                var term = instruction.OpCode.Code == Code.Newarr ? ArrayElement(type) : Type(type);
                typeOperands?.Add(admittedInstruction, term);
                return $".type ({term})";
            case MethodReference callee:
                var called = (MethodReference)original.Operand;
                if (called.DeclaringType is ArrayType { IsVector: false })
                {
                    if (!reachable.Contains(admittedInstruction) &&
                        admittedInstruction.Previous is { } prefix && !reachable.Contains(prefix) &&
                        ArrayAddress.Read(original) is { } address)
                        return $".arrayAddress {address.Element} {address.Rank}";
                    throw new UnboundOperand(admitted, admittedInstruction).Error(
                        "Unsupported metadata signature: general array. Only an unreachable readonly. call " +
                        "to a rectangular primitive array's Address member is supported.");
                }
                bool monitor = imports?.MonitorOperand(admittedInstruction) == true;
                return $".call {Call(callee, called, admittedInstruction, reachable, monitor)}";
            case Mono.Cecil.CallSite site when instruction.OpCode.Code == Code.Calli:
                return $".indirectCall ({Type(site.ReturnType)}) "+
                    $"{List(site.Parameters.Select(parameter => Type(parameter.ParameterType)))} "+
                    $"{Bool(site.HasThis)} {Bool(site.ExplicitThis)} {(int)site.CallingConvention}";
            case FieldReference field:
                if (field.FieldType is IModifierType && Carried(field))
                {
                    var module = Original(method.Module);
                    if (!VolatileFields.ValidUse(module, Pinned.Metadata(module), original))
                        throw new UnboundOperand(admitted, admittedInstruction)
                            .Error($"Unsupported modified field access: {field.FullName}");
                }
                var (owner, index, held, isStatic) = FieldOperand(admitted, admittedInstruction, field);
                var name = FieldName(method, instructions.Position(instruction)).ToLean();
                return $".field ({owner}) {index} ({held}) {name} {Bool(isStatic)}";
            case string text: return $".text {Quote(text)}";
            case float number: return $".text {Quote("float:" + BitConverter.SingleToInt32Bits(number).ToString(CultureInfo.InvariantCulture))}";
            case double number: return $".text {Quote("double:" + BitConverter.DoubleToInt64Bits(number).ToString(CultureInfo.InvariantCulture))}";
            case sbyte or byte or short or ushort or int or uint or long or ulong:
                return $".integer ({Convert.ToString(instruction.Operand, CultureInfo.InvariantCulture)})";
            default: throw new InvalidDataException("Unsupported raw CIL operand: " + instruction.Operand.GetType().Name);
        }
    }

    /// <summary>
    /// The type term of the type operand of <paramref name="instruction"/>, as the last method's
    /// <c>method{n}Closed</c> states it; the emitted instruction must carry the same term.
    /// </summary>
    internal string ClosedOperandOf(Instruction instruction) =>
        closedTypes.TryGetValue(instruction, out var term) ? term
            : throw new InvalidDataException("No closed operand term for the instruction at " + instruction.Offset);

    internal static string ConstraintType(TypeReference type) => type is RequiredModifierType modifier
        ? LayoutEvidence.Identity(modifier.ModifierType) + "!" + LayoutEvidence.Identity(modifier.ElementType)
        : LayoutEvidence.InterfaceIdentity(type);

    static readonly string ValueTypeConstraint = TypeTests.RuntimeScope + "::System.ValueType";
    static readonly string UnmanagedTypeConstraint = TypeTests.RuntimeScope +
        "::System.Runtime.InteropServices.UnmanagedType!" + ValueTypeConstraint;

    static string Constraint(TypeReference type)
    {
        var identity = ConstraintType(type);
        return identity == ValueTypeConstraint ? "Extraction.valueTypeConstraint" :
            identity == UnmanagedTypeConstraint ? "Extraction.unmanagedTypeConstraint" : Quote(identity);
    }

    // A constraint naming generic parameters, such as `T : I<T>`, is closed per instantiation in Lean.
    string ParameterConstraint(GenericParameter parameter) => DeclaredParameterConstraint(parameter, methodParameterCount);

    string DeclaredParameterConstraint(GenericParameter parameter, int methodArity)
    {
        var types = parameter.Constraints.Select(constraint => constraint.ConstraintType).ToArray();
        var open = types.Where(type => type.ContainsGenericParameter)
            .Select(type => RenderType(type, false, false, methodArity, layouts)).ToArray();
        return $"{{ flags := {(uint)parameter.Attributes}, " +
            $"types := {List(types.Where(type => !type.ContainsGenericParameter).Select(Constraint))}" +
            (open.Length == 0 ? "" : $", interfaces := {List(open)}") + " }";
    }

    string Locals(MethodDefinition method, bool monitor) =>
        List(method.Body.Variables.Select(local => monitor && MonitorEffects.IsGate(local.VariableType)
            ? ObjectType(local.VariableType) : LocalType(local.VariableType)));

    string Method(MethodDefinition method, MethodDefinition original, MethodDefinition admitted,
        IReadOnlySet<Instruction> reachable, string staticInput, Dictionary<Instruction, string>? typeOperands = null)
    {
        methodParameterCount = method.GenericParameters.Count;
        var instructions = new InstructionIndex(method);
        var constraints = method.GenericParameters.Select(ParameterConstraint).ToArray();
        var ownerConstraints = MethodSpecialization.Source(method) is null
            ? method.DeclaringType.GenericParameters.Select(ParameterConstraint).ToArray() : [];
        if (method.MetadataToken.ToUInt32() != admitted.MetadataToken.ToUInt32() ||
            method.Body.Instructions.Count != admitted.Body.Instructions.Count)
            throw new InvalidDataException("Specialization instruction mapping differs from the original method.");
        IEnumerable<string> code = method.Body.Instructions.Select((instruction, index) =>
        {
            var selected = admitted.Body.Instructions[index];
            if (instruction.Offset != selected.Offset || instruction.OpCode.Value != selected.OpCode.Value)
                throw new InvalidDataException("Specialization instruction mapping changed an offset or opcode.");
            var operand = Operand(method, instructions, instruction, original.Body.Instructions[index],
                admitted, selected, reachable, typeOperands);
            return $"{{ offset := {instruction.Offset}, opcode := {InstructionOperands.RawOpcode(instruction)}, " +
                $"operand := {operand} }}";
        });
        var owner = Quote(LayoutEvidence.Identity(method.DeclaringType));
        var classOwner = ObjectReceiver(method);
        var receiverClass = classOwner ? $"some ({ReceiverClass(method)})" : "none";
        var objectFields = classOwner ? layouts.Metadata.ClassFieldCount(method.DeclaringType) : 0;
        var objectBases = classOwner ? ObjectTypes.BaseList(method.DeclaringType) : "[]";
        // The original and the closed definition list the same fields, resolved against the admitted module's
        // layouts: instantiation keeps the original's list.
        var objectStructs = classOwner && method.IsConstructor && !method.IsStatic
            ? List(ObjectTypes.StructFields(admitted.DeclaringType, layouts.Metadata).Select(entry =>
                $"({entry.Index}, {Type(entry.Type)}, {layouts.Metadata.Size(entry.Type)})"))
            : "[]";
        bool monitor = imports?.UsesMonitor(admitted) == true;
        var (parameters, returnType) = SignatureTypes(method, monitor);
        var locals = Locals(method, monitor);
        var handlers = Handlers(method);
        // Lines break only after a comma, so the emitted definition stays on one line.
        return $$"""
            { token := {{method.MetadataToken.ToUInt32()}}, owner := {{owner}},
            ownerParameters := {{List(ownerConstraints)}},
            ownerArgumentCount := {{MethodSpecialization.OwnerArguments(method).Count}},
            receiverClass := {{receiverClass}}, objectFieldCount := {{objectFields}},
            objectBases := {{objectBases}}, objectStructFields := {{objectStructs}},
            hasThis := {{Bool(method.HasThis)}},
            explicitThis := {{Bool(method.ExplicitThis)}}, callingConvention := {{(byte)method.CallingConvention}},
            attributes := {{(uint)method.Attributes}}, implementation := {{(uint)method.ImplAttributes}},
            returnType := {{returnType}}, parameters := {{parameters}},
            locals := {{locals}}, initLocals := {{Bool(method.Body.InitLocals)}},
            maxStack := {{method.Body.MaxStackSize}}, genericParameters := {{List(constraints)}},
            {{staticInput}}code := cil_list%{{List(code)}}{{handlers}} }
            """.ReplaceLineEndings(" ");
    }

    // A body without clauses omits the field, which defaults to none.
    string Handlers(MethodDefinition method)
    {
        var clauses = ExceptionClauses.Of(method);
        if (clauses.Length == 0) return "";
        return ", handlers := " + List(clauses.Select(clause =>
            $"{{ tryStart := {clause.TryStart}, tryEnd := {clause.TryEnd}, " +
            $"handlerStart := {clause.HandlerStart}, handlerEnd := {clause.HandlerEnd}, " +
            $"kind := {(clause.CatchType is { } caught ? $".catch ({Type(caught)})" : ".finally")} }}"));
    }

    static bool ObjectReceiver(MethodDefinition method) =>
        ObjectTypes.ObjectReceiver(method) || method.HasThis && ObjectTypes.IsStringDefinition(method.DeclaringType);

    // A generic class member's receiver is its definition applied to its arguments: in an untouched definition its
    // own parameters, numbered after the method's, and in a specialization the closed arguments.
    string ReceiverClass(MethodDefinition method)
    {
        var owner = MethodSpecialization.DeclaringType(method);
        if (owner is TypeDefinition { HasGenericParameters: true } definition)
        {
            var open = new GenericInstanceType(definition);
            foreach (var parameter in definition.GenericParameters) open.GenericArguments.Add(parameter);
            owner = open;
        }
        return owner is GenericInstanceType ? Type(owner, true) : ObjectType(owner);
    }

    // The generic context is set here, so a type-level parameter is numbered by this method, not the last one.
    (string Parameters, string ReturnType) SignatureTypes(MethodDefinition method, bool monitor)
    {
        methodParameterCount = method.GenericParameters.Count;
        return (List(method.Parameters.Select(parameter => Parameter(parameter.ParameterType, monitor))),
            Type(MethodReturns.Runtime(method.ReturnType)));
    }

    /// <summary>
    /// The method's DeclaredSignature: the receiver kind, types and localsinit flag of method{n}Closed. Fields at
    /// their default are omitted.
    /// </summary>
    internal string Declared(MethodDefinition method)
    {
        var receiver = method.HasThis
            ? $"receiver := some .{(ObjectReceiver(method) ? "object" : "reference")}, " : "";
        var (parameters, returnType) = SignatureTypes(method, imports?.UsesMonitor(method) == true);
        var initLocals = method.Body.InitLocals ? "" : ", initLocals := false";
        return $"{{ {receiver}parameters := {parameters}, returnType := {returnType}{initLocals} }}";
    }

    /// <summary>The constructions of a caller bound to a constructor image whose rows start at <c>Base</c>.</summary>
    internal sealed record Binding(int Base, IReadOnlyList<int> Pcs);

    internal void EmitMethod(StringBuilder lean, MethodDefinition method, int number,
        IReadOnlySet<Instruction> reachable, int methodCount, string staticInput, StringBuilder? decoderInputs = null,
        bool compareOriginal = false, Binding? binding = null, bool appendsRows = false)
    {
        // A bound caller's original and body are the binder's, derived from the source definitions.
        var source = binding is null ? "" : "Source";
        var original = (MethodDefinition)Original(method.Module).LookupToken(method.MetadataToken);
        CheckUnlinkedCalls(method, reachable);
        var originalEvidence = Method(original, original, method, reachable, staticInput);
        // Token operands are spelled in the original's generic context, as its code is.
        var body = Body(original, method, reachable, number, $"method{number}{source}Body");
        closedTypes.Clear();
        var closedEvidence = Method(method, original, method, reachable, staticInput, closedTypes);
        ExternalIdentities.Emit(lean, decoderInputs);
        var originalInput = $"def method{number}{source}Original : Extraction.RawMethod := {originalEvidence}";
        // A bound caller's closed definition is evaluated from its source body, so its decoder inputs carry them.
        var carried = binding is null ? null : decoderInputs;
        lean.AppendLine(originalInput);
        (compareOriginal ? decoderInputs! : carried)?.AppendLine(originalInput);
        lean.AppendLine(body.Bytes);
        carried?.AppendLine(body.Bytes);
        if (body.Slices.Length > 0)
            foreach (var line in body.Slices.Split('\n'))
            {
                lean.AppendLine(line);
                carried?.AppendLine(line);
            }
        var hasImports = imports?.SlotCount > 0;
        var bodyImports = hasImports ? $""" method{number}BodyImports""" : "";
        if (hasImports)
            lean.AppendLine($"""
                /-- The imported calls selected by this method's direct links. -/
                def method{number}BodyImports : Extraction.BodyImports :=
                  importIndex.forLinks {methodCount} method{number}Links
                """);
        lean.AppendLine(body.Definition);
        carried?.AppendLine(body.Definition);
        if (binding is not null)
        {
            var bound = $"""
                {ManagedConstructorPackage.BindingLimit}
                /-- This caller with its constructions bound to the image's CoreLib definitions. -/
                cil_evaluated method{number}Binding : Runtime.Net11WinX64.BoundCaller :=
                  constructorImage.bindCaller? {binding.Base} method{number}SourceBody method{number}SourceOriginal
                    [{string.Join(", ", binding.Pcs)}]
                def method{number}Original : Extraction.RawMethod := method{number}Binding.original
                theorem method{number}Original_eq : method{number}Binding.original = method{number}Original := rfl
                def method{number}Body : Extraction.BodyEvidence := method{number}Binding.body
                """;
            lean.AppendLine(bound);
            carried?.AppendLine(bound);
        }
        var typeArguments = $"def method{number}TypeArgumentsRaw : List Extraction.TypeExpr := " +
            List(MethodSpecialization.Arguments(method).Select(Type));
        lean.AppendLine(typeArguments);
        // The appended rows' call table lists every local method with its type arguments.
        if (appendsRows) decoderInputs?.AppendLine(typeArguments);
        var closedHeader = $"def method{number}Closed : Extraction.RawMethod := ";
        var originalName = $"method{number}Original";
        var sameMethod = binding is not null || originalEvidence == closedEvidence;
        lean.AppendLine(closedHeader + (sameMethod ? originalName : closedEvidence));
        // Decoder inputs for an unbound method can be used without its original declaration.
        decoderInputs?.AppendLine(closedHeader + (binding is null ? closedEvidence : originalName));
        lean.AppendLine($"def method{number}DispatchTypes : List Extraction.DispatchType := {DispatchTypes(method)}");
        // Direct equality proofs avoid a separate structural decision over the raw metadata.
        lean.AppendLine(string.Join(" ",
            $"""theorem method{number}_specialization_validated : Extraction.SpecializationValid rawLayouts""",
            $"""method{number}Original method{number}TypeArgumentsRaw method{number}Closed""",
            $"""method{number}Reachable method{number}RawArguments := by constructor <;> cil_kernel_rfl"""));
        var assembly = $"assembly{Pinned.Index(method.Module)}";
        var proofs = string.Join(", ", body.Identified, body.TablesValid, "by cil_kernel_rfl",
            "pinned_identities_listed", "rfl", "by cil_kernel_rfl", "by cil_kernel_rfl", "by cil_body_decodes");
        // The bound body carries the dependency slices, so the kernel decides it whole.
        lean.AppendLine(string.Join(" ",
            $"""theorem method{number}_body_validated : Extraction.BodyDecodes {pinTable} platformDefinitions""",
            $"""{assembly} method{number}Body method{number}Original method{number}TypeArgumentsRaw""",
            $"""method{number}Signature{bodyImports} :=""",
            binding is null ? $"\u27e8{proofs}\u27e9" : "by decide +kernel"));
    }

    /// <summary>The decoded value opcodes whose operands need no storage, model or target resolution.</summary>
    internal static readonly FrozenSet<Code> SimpleOpcodes = new[]
    {
        Code.Nop, Code.Dup, Code.Pop, Code.Ret, Code.Throw,
        Code.Ldarg_0, Code.Ldarg_1, Code.Ldarg_2, Code.Ldarg_3,
        Code.Ldloc_0, Code.Ldloc_1, Code.Ldloc_2, Code.Ldloc_3,
        Code.Stloc_0, Code.Stloc_1, Code.Stloc_2, Code.Stloc_3,
        Code.Localloc,
        Code.Ldc_I4_M1, Code.Ldc_I4_0, Code.Ldc_I4_1, Code.Ldc_I4_2, Code.Ldc_I4_3, Code.Ldc_I4_4, Code.Ldc_I4_5,
        Code.Ldc_I4_6, Code.Ldc_I4_7, Code.Ldc_I4_8, Code.Ldnull,
        Code.Ldind_I1, Code.Ldind_U1, Code.Ldind_I2, Code.Ldind_U2, Code.Ldind_I4, Code.Ldind_U4, Code.Ldind_I8,
        Code.Ldind_I, Code.Stind_I1, Code.Stind_I2, Code.Stind_I4, Code.Stind_I8, Code.Stind_I,
        Code.Ldlen, Code.Ldelem_I1, Code.Ldelem_U1, Code.Ldelem_I2, Code.Ldelem_U2, Code.Ldelem_I4, Code.Ldelem_U4,
        Code.Ldelem_I8, Code.Ldelem_I, Code.Ldelem_Ref, Code.Stelem_I, Code.Stelem_I1, Code.Stelem_I2,
        Code.Stelem_I4, Code.Stelem_I8, Code.Stelem_Ref,
        Code.Readonly, Code.Leave, Code.Leave_S, Code.Endfinally,
        Code.Br_S, Code.Brfalse_S, Code.Brtrue_S, Code.Beq_S, Code.Bge_S, Code.Bgt_S, Code.Ble_S, Code.Blt_S,
        Code.Bne_Un_S, Code.Bge_Un_S, Code.Bgt_Un_S, Code.Ble_Un_S, Code.Blt_Un_S,
        Code.Br, Code.Brfalse, Code.Brtrue, Code.Beq, Code.Bge, Code.Bgt, Code.Ble, Code.Blt,
        Code.Bne_Un, Code.Bge_Un, Code.Bgt_Un, Code.Ble_Un, Code.Blt_Un,
        Code.Add, Code.Sub, Code.Mul, Code.Div, Code.Div_Un, Code.Rem, Code.Rem_Un, Code.And, Code.Or, Code.Xor,
        Code.Shl, Code.Shr, Code.Shr_Un, Code.Neg, Code.Not,
        Code.Add_Ovf, Code.Add_Ovf_Un, Code.Mul_Ovf, Code.Mul_Ovf_Un, Code.Sub_Ovf, Code.Sub_Ovf_Un,
        Code.Ceq, Code.Cgt, Code.Cgt_Un, Code.Clt, Code.Clt_Un,
        Code.Conv_I1, Code.Conv_I2, Code.Conv_I4, Code.Conv_I8, Code.Conv_I,
        Code.Conv_U1, Code.Conv_U2, Code.Conv_U4, Code.Conv_U8, Code.Conv_U,
        Code.Conv_Ovf_I1, Code.Conv_Ovf_I2, Code.Conv_Ovf_I4, Code.Conv_Ovf_I8, Code.Conv_Ovf_I,
        Code.Conv_Ovf_U1, Code.Conv_Ovf_U2, Code.Conv_Ovf_U4, Code.Conv_Ovf_U8, Code.Conv_Ovf_U,
        Code.Conv_Ovf_I1_Un, Code.Conv_Ovf_I2_Un, Code.Conv_Ovf_I4_Un, Code.Conv_Ovf_I8_Un, Code.Conv_Ovf_I_Un,
        Code.Conv_Ovf_U1_Un, Code.Conv_Ovf_U2_Un, Code.Conv_Ovf_U4_Un, Code.Conv_Ovf_U8_Un, Code.Conv_Ovf_U_Un,
    }.ToFrozenSet();

    /// <summary>
    /// The opcodes Lean's `Instruction.ofRaw?` decodes for some operand, the set `Instruction.valueOpcode` holds;
    /// `Instruction.ofRaw` writes a hole for every other one. Tests/DecodedOpcodes.cs compares the two.
    /// </summary>
    internal static readonly FrozenSet<Code> DecodedOpcodes = SimpleOpcodes.Concat(new[]
    {
        Code.Ldarg_S, Code.Ldarg, Code.Ldarga_S, Code.Ldarga, Code.Starg_S, Code.Starg,
        Code.Ldloc_S, Code.Ldloc, Code.Stloc_S, Code.Stloc, Code.Ldloca_S, Code.Ldloca,
        Code.Ldc_I4_S, Code.Ldc_I4, Code.Ldc_I8, Code.Ldstr, Code.Newarr, Code.Ldelem_Any,
        Code.Stelem_Any, Code.Ldelema, Code.Ldobj, Code.Stobj, Code.Initobj, Code.Cpobj, Code.Sizeof,
        Code.Castclass, Code.Isinst, Code.Ldfld, Code.Ldflda, Code.Stfld, Code.Ldsfld, Code.Ldsflda, Code.Stsfld,
        Code.Call, Code.Constrained,
        Code.Callvirt, Code.Newobj, Code.Ldftn, Code.Calli, Code.Switch,
        Code.Cpblk, Code.Initblk, Code.Unaligned, Code.Ldtoken
    }).ToFrozenSet();

    /// <summary>The opcodes extraction takes the decoder to read: `DecodedOpcodes`, unless a test narrows the set in
    /// its own process to drive a decoder refusal through the extractor.</summary>
    internal static IReadOnlySet<Code> ExtractedOpcodes { get; set; } = DecodedOpcodes;

    /// <summary>A reachable opcode has no decoder, or its call operand has no matching resolved target.</summary>
    internal enum RefusalKind { Hole, UnboundCall }

    /// <summary>The first live pc, in body order, at which the decoder gives no instruction, with that
    /// instruction.</summary>
    internal sealed record DecodeRefusal(int Pc, Instruction At, RefusalKind Kind);

    /// <summary>The extraction refusal of a method whose decoder refuses a live pc; an admitted method is always
    /// defined from its decoder, so no extraction is written for it.</summary>
    internal sealed class UndecodedInstruction(MethodDefinition method, DecodeRefusal refusal) : Exception($"""
        IL_{refusal.At.Offset:x4}: Unsupported instruction: {Reason(refusal)}
          at pc {refusal.Pc} of {method.FullName}
        """)
    {
        /// <summary>The method whose decoder refuses the instruction.</summary>
        internal MethodDefinition Method { get; } = method;

        /// <summary>The refused pc and instruction.</summary>
        internal DecodeRefusal Refusal { get; } = refusal;

        static string Reason(DecodeRefusal refusal) => refusal.Kind == RefusalKind.Hole
            ? $"the decoder has no form for {refusal.At.OpCode.Name}"
            : $"the decoder cannot bind the {refusal.At.OpCode.Name} operand with its prefixes";
    }

    /// <summary>
    /// The first live instruction without an admitted opcode, field or call binding. Dead sites keep their raw opcode.
    /// </summary>
    internal static DecodeRefusal? FirstDecodeRefusal(MethodDefinition method, IReadOnlySet<Instruction> reachable,
        ResolvedCallSites calls, ImportResolution? imports, IReadOnlySet<Instruction>? boundConstructors = null)
    {
        var instructions = method.Body.Instructions;
        var throws = Throws.Analyze(method, boundConstructors);
        var interpolations = Interpolations.Analyze(method);
        var delegates = DelegateCaches.Analyze(method);
        for (var pc = 0; pc < instructions.Count; pc++)
        {
            var instruction = instructions[pc];
            if (!reachable.Contains(instruction)) continue;
            if (boundConstructors?.Contains(instruction) == true || throws.Operands.Contains(instruction) ||
                throws.Raises.ContainsKey(instruction) || interpolations.Folded.Contains(instruction) ||
                delegates.Owned.Contains(instruction))
            {
                continue;
            }
            if (instruction.OpCode.Code == Code.Tail && instruction.Next?.OpCode.Code is Code.Call or Code.Calli)
                continue;
            if (instruction.OpCode.Code is Code.Ldsfld or Code.Ldsflda ||
                instruction.OpCode.Code == Code.Ldtoken && instruction.Operand is FieldReference)
                continue;
            if (!ExtractedOpcodes.Contains(instruction.OpCode.Code) || UndecodedFieldAccess(instruction))
                return new(pc, instruction, RefusalKind.Hole);
            if (!calls.BindsOperand(instruction, imports)) return new(pc, instruction, RefusalKind.UnboundCall);
        }
        return null;
    }

    // The decoder reads a field instruction on any instance field except one of a generic class instance, whose
    // raw owner `Type` writes as an object application. A wrong answer fails at `cil_decoded_method`.
    static bool UndecodedFieldAccess(Instruction instruction) =>
        instruction.OpCode.Code is Code.Ldfld or Code.Ldflda or Code.Stfld &&
        ((FieldReference)instruction.Operand).DeclaringType is GenericInstanceType owner &&
        ObjectTypes.Reference(owner);

    static readonly HashSet<Instruction> EmptySet = [];

    // A body's metadata tokens are the four bytes after the opcode of these operand kinds.
    static bool HasToken(OpCode opcode) => opcode.OperandType is OperandType.InlineMethod or OperandType.InlineField
        or OperandType.InlineType or OperandType.InlineString or OperandType.InlineSig or OperandType.InlineTok;

    /// <summary>
    /// The body bytes of an original method and its token table: each token read from the body, with the operand
    /// the extractor resolved it to. The Lean decoder reads the same bytes and checks them against the code.
    /// </summary>
    (string Bytes, string Slices, string Definition, string Identified, string TablesValid) Body(
        MethodDefinition original, MethodDefinition admitted,
        IReadOnlySet<Instruction> reachable, int number, string bodyName)
    {
        var body = Pinned.Body(original);
        var bytes = body.Bytes;
        var instructions = new InstructionIndex(original);
        var operands = new List<(uint Token, string Key, string Operand)>();
        var positions = new Dictionary<uint, int>();
        var statics = new List<string>();
        for (var index = 0; index < original.Body.Instructions.Count; index++)
        {
            var instruction = original.Body.Instructions[index];
            if (!HasToken(instruction.OpCode)) continue;
            var token = TokenOperand(original, body, instruction);
            if (BoundStatic(instruction)) statics.Add($"({index}, {token})");
            var site = admitted.Body.Instructions[index];
            // An external identity is a materialized name at a reachable site and a literal at an unreachable
            // one. The literal spelling names the operand, so two sites share a token only if it agrees.
            var key = Operand(original, instructions, instruction, instruction, admitted, site, EmptySet);
            var operand = Operand(original, instructions, instruction, instruction, admitted, site, reachable);
            var known = positions.GetValueOrDefault(token, -1);
            if (known < 0)
            {
                positions[token] = operands.Count;
                operands.Add((token, key, operand));
            }
            else if (operands[known].Key != key)
                throw new InvalidDataException($"""
                    Metadata token 0x{token:X8} resolves to two operands in {original.FullName}.
                      The body evidence holds one operand per token.
                    """);
            // The kernel decides the equality of a literal and its materialized name, so the table may hold
            // either; the name spares the reachable site a conversion.
            else if (reachable.Contains(site)) operands[known] = (token, key, operand);
        }
        // A catch class token sits in the exception section, not in the code, and names its class as a type operand.
        foreach (var handler in original.Body.ExceptionHandlers)
        {
            if (handler.CatchType is not { } caught) continue;
            var token = caught.MetadataToken.ToUInt32();
            var operand = $".type ({Type(caught)})";
            var known = positions.GetValueOrDefault(token, -1);
            if (known < 0)
            {
                positions[token] = operands.Count;
                operands.Add((token, operand, operand));
            }
            else if (operands[known].Key != operand)
                throw new InvalidDataException(
                    $"Metadata token 0x{token:X8} resolves to two operands in {original.FullName}.");
        }
        // Each closed instantiation carries its own bytes and metadata slice, built from the open definition and the
        // assembly, so a method's component names no other method and does not depend on which instantiations the
        // extraction holds or in which order.
        var data = ByteLiterals.Of(bytes);
        var classOwner = ObjectTypes.ObjectReceiver(original);
        var arguments = MethodSpecialization.Arguments(admitted);
        var definitions = new HashSet<TypeDefinition>();
        var instantiation = arguments.Count == 0 ? "" :
            $", instantiation := {List(arguments.Select(argument => InstanceArgument(argument, definitions)))}";
        var (rows, assemblies) = (metadata ?? throw new InvalidOperationException(
            "Method evidence requires the pinned assemblies.")).Method(original,
            operands.Select(entry => entry.Token).Append(original.Body.LocalVarToken.ToUInt32())
                .Where(token => token != 0), classOwner, definitions);
        // The decoder's checked result supplies the same indexed metadata to every body check.
        var slices = $"def method{number}Metadata : Extraction.MethodMetadata := {rows}\n" +
            $"cil_evaluated method{number}Tables : List Extraction.IndexTables := " +
            $"method{number}Metadata.tables.toOption\n" +
            $"def method{number}Names : Extraction.MethodNames := " +
            $"{Names(original, classOwner, admitted.FullName, Pinned.Index(Pinned.Working(original.Module)))}\n" +
            $"theorem method{number}_tables_valid : Extraction.tablesMatch method{number}Metadata " +
            $"method{number}Tables = true := Extraction.tablesMatch_of_result method{number}Tables_eq";
        var table = List(operands.Select(entry => $"({entry.Token}, {entry.Operand})"));
        var identities = List(assemblies.Select(index => $"assembly{index}Identity"));
        var identified = assemblies.Reverse().Aggregate("Extraction.AllIdentified.nil",
            (rest, index) => $"(Extraction.AllIdentified.cons assembly{index}_identified {rest})");

        var bodyImports = imports?.SlotCount > 0 ? $""", imports := method{number}BodyImports""" : "";
        var staticTokens = statics.Count == 0 ? "" : $", statics := {List(statics)}";
        var platform = $"""platformDefinitions{instantiation}{staticTokens}{bodyImports}""";
        var definition = string.Join(" ",
            $$"""def {{bodyName}} : Extraction.BodyEvidence := { bytes := method{{number}}Bytes,""",
            $$"""tokens := { operands := {{table}} }, metadata := method{{number}}Metadata,""",
            $"""identities := {identities}, tables := method{number}Tables, names := method{number}Names,""",
            "pinned := pinnedIndex, layoutDeclarations := Extraction.layoutDeclarations rawLayouts,",
            $$"""platform := {{platform}} }""");
        return ($"""def method{number}Bytes : List Nat := {data}""", slices, definition,
            identified, $"""method{number}_tables_valid""");
    }

    /// <summary>
    /// The owner and base class names the method's metadata spells and the signature the extraction selects it by,
    /// as UTF-8 bytes: Lean reads the same names from the carried rows and proves by <c>cil_kernel_rfl</c> that they
    /// spell the strings the evidence states.
    /// </summary>
    static string Names(MethodDefinition original, bool classOwner, string signature, int assembly)
    {
        var bases = classOwner
            ? ObjectTypes.Bases(original.DeclaringType)
                .Select(type => $"({ByteLiterals.Utf8(ObjectTypes.BaseScope(type))}, {ClassName(type)})")
            : [];
        return $"{{ assembly := some assembly{assembly}Identity, " +
            $"owner := {ByteLiterals.Utf8(LayoutEvidence.Identity(original.DeclaringType))}, bases := {List(bases)}, " +
            $"signature := {ByteLiterals.Utf8(signature)} }}";
    }

    // Closed arguments name a carried definition row or a platform entry. Lean resolves their kinds.
    string InstanceArgument(TypeReference type, HashSet<TypeDefinition> definitions) => type switch
    {
        _ when type.IsPrimitive || type.MetadataType is MetadataType.String or MetadataType.Object =>
            $".primitive {(int)type.MetadataType}",
        ArrayType { IsVector: true } array => $".szarray ({InstanceArgument(array.ElementType, definitions)})",
        GenericInstanceType generic => $"""
            .genericInst {ArgumentHead(generic.ElementType, definitions)} {InstanceArguments(generic, definitions)}
            """,
        _ => $".named {ArgumentHead(type, definitions)}"
    };

    string InstanceArguments(GenericInstanceType generic, HashSet<TypeDefinition> definitions)
    {
        var chain = new StringBuilder();
        foreach (var argument in generic.GenericArguments)
            chain.Append($"(.cons ({InstanceArgument(argument, definitions)}) ");
        return chain.Append(".nil").Append(')', generic.GenericArguments.Count).ToString();
    }

    string ArgumentScope(AssemblyNameReference reference, ModuleDefinition module) =>
        ReferencedAssembly(reference, module).ToLean();

    // The assembly a reference row of the module names, as Lean reads the row.
    AssemblyName ReferencedAssembly(AssemblyNameReference reference, ModuleDefinition module) =>
        AssemblyName.Of(reference, Pinned.IdentityMetadata(module)) ??
            throw new InvalidDataException($"Invalid assembly scope for {reference.Name}");

    string ArgumentHead(TypeReference type, HashSet<TypeDefinition> definitions)
    {
        if (type.Scope is AssemblyNameReference reference && Pinned.IsPlatform(reference))
        {
            statedTypes.Add(type);
            var parts = PlatformDefinitions.NameParts(type).Select(ByteLiterals.Utf8);
            return $"(.platform {ArgumentScope(reference, type.Module)} {List(parts)})";
        }
        var definition = type.Resolve() ?? throw new InvalidDataException($"Unresolved type argument {type.FullName}");
        definitions.Add(definition);
        var scope = ArgumentScope(definition.Module.Assembly.Name, definition.Module);
        return $"(.definition {scope} {definition.MetadataToken.ToUInt32()})";
    }

    static uint TokenOperand(MethodDefinition original, MethodBodyBytes.Body body, Instruction instruction)
    {
        var at = body.HeaderLength + instruction.Offset + instruction.OpCode.Size;
        if (at + sizeof(uint) > body.Bytes.Length)
            throw new InvalidDataException($"Method body of {original.FullName} ends inside a token operand.");
        return BinaryPrimitives.ReadUInt32LittleEndian(body.Bytes.AsSpan(at, sizeof(uint)));
    }

    /// <summary>
    /// The identity block of each pinned assembly: its table header and <c>Assembly</c> row, a function of the
    /// assembly alone, so every extraction of it writes the same bytes.
    /// </summary>
    internal void EmitAssemblyMetadata(StringBuilder lean)
    {
        var slices = metadata ??
            throw new InvalidOperationException("Method evidence requires the pinned assemblies.");
        foreach (var (module, index) in Pinned.Modules.Select((module, index) => (module, index)))
        {
            var identity = AssemblyName.Of(module.Assembly.Name, Pinned.IdentityMetadata(module)) ??
                throw new InvalidDataException($"Invalid assembly row in {module.Assembly.Name.Name}");
            lean.AppendLine($"def assembly{index}Metadata : Extraction.AssemblyMetadata := " +
                slices.AssemblyBlock(module));
            lean.AppendLine($"def assembly{index}Identity : CIL.AssemblyName := {identity.ToLean()}");
            // The assembly's header bytes decode to the stated header and its row names this identity: one proof for
            // every method of the assembly.
            lean.AppendLine($"theorem assembly{index}_identified : Extraction.AssemblyIdentified " +
                $"assembly{index}Metadata assembly{index}Identity := " +
                "⟨by cil_kernel_rfl, by first | cil_kernel_rfl | decide +kernel⟩");
        }
        // Identities only: hashes and MVIDs change with every rebuild, so they stay in identity.json for `check`.
        var pins = Pinned.Pins.ToArray();
        for (var k = 0; k < pins.Length; k++)
        {
            lean.AppendLine($"def assembly{k} : Extraction.AssemblyPin := ⟨assembly{k}Identity⟩");
            // Type expressions still scope types by display text; this is the pin's, checked against its identity.
            lean.AppendLine($"def assembly{k}Scope : String := {Quote(pins[k].Identity)}");
            lean.AppendLine($"theorem assembly{k}_scope : assembly{k}Identity.spelling = " +
                $"Extraction.bytesOf assembly{k}Scope := by cil_kernel_rfl");
        }
        lean.AppendLine($"def {assemblyTable} : List Extraction.AssemblyPin := [" +
            string.Join(", ", Enumerable.Range(0, pins.Length).Select(k => $"assembly{k}")) + "]");
        // Every body lists these identities; one proof that they are the pins' serves them all.
        if (packagePins)
            lean.AppendLine(
                $"def assemblies : List Extraction.AssemblyPin := Runtime.Net11WinX64.packagePins {assemblyTable}");
        lean.AppendLine("def pinnedIdentities : List CIL.AssemblyName := " + List(Pinned.Modules
            .Select((_, index) => $"assembly{index}Identity")
            .Concat(packagePins ? ["Runtime.Net11WinX64.coreIdentity"] : [])));
        lean.AppendLine("def pinnedIndex : Extraction.PinnedIndex := cil_pin_index pinnedIdentities");
        lean.AppendLine("#print axioms pinnedIndex");
        // The platform definitions go here once every method's slices are known; see InsertPlatformDefinitions.
        platformAt = lean.Length;
        lean.AppendLine("theorem pinned_identities_listed : pinnedIndex.identities = " +
            $"{pinTable}.map (·.identity) := rfl");
    }

    /// <summary>
    /// Inserts the platform definitions where <see cref="EmitAssemblyMetadata"/> left room, once every method's
    /// evidence is written: every body is checked against this one list, and Lean refuses a reliance on a platform
    /// type it does not state.
    /// </summary>
    internal void InsertPlatformDefinitions(StringBuilder lean)
    {
        var platform = Platform();
        var definitions = platform.Lean(assembly => assembly.ToLean());
        lean.Insert(platformAt, $"""
            set_option maxRecDepth {platform.Depth} in
            def platformDefinitions : Extraction.PlatformTable := platform_table% {definitions}

            """);
    }

    // The platform types the carried TypeRef rows and the stated type arguments name, under the core library the
    // entry module's System.Object resolves to.
    PlatformDefinitions<AssemblyName> Platform()
    {
        var slices = metadata ??
            throw new InvalidOperationException("Method evidence requires the pinned assemblies.");
        var coreLibrary = Pinned.Original(Pinned.Modules.First()).TypeSystem.Object.Resolve()?.Module ??
            throw new InvalidDataException("System.Object does not resolve for the platform definitions.");
        var definitions = new PlatformDefinitions<AssemblyName>(coreLibrary, ReferencedAssembly);
        foreach (var group in slices.TypeReferences.GroupBy(reference => reference.Module))
        {
            var reader = Pinned.Metadata(group.Key).Reader;
            definitions.Add(group.Key, reader, group.Select(reference => reference.Handle), Pinned.IsPlatform);
            // A type whose members are called through assumed contracts is stated as an interface, which is part of
            // that assumption: its assembly is never read.
            foreach (var handle in group.Select(reference => reference.Handle))
                if (group.Key.LookupToken(MetadataTokens.GetToken(handle)) is TypeReference type &&
                    InterfaceAssumptions.Opaque(type))
                {
                    // The decoder's opaque owner fallback requires a completely undescribed assembly.
                    if (type.Scope is AssemblyNameReference scope &&
                        unlinkedOwners.TryGetValue(ReferencedAssembly(scope, type.Module), out var operand))
                        throw operand.Error("Unreachable call has no definition in an assumed interface assembly: " +
                            $"{operand.At.Operand}\n  The declaration of {type.FullName} does not cover this owner.");
                    definitions.AddAssumedInterface(type);
                }
        }
        foreach (var type in statedTypes) definitions.Add(type, Pinned.IsPlatform);
        return definitions;
    }

    string DispatchTypes(MethodDefinition method)
    {
        var receivers = method.Body.Instructions.Where(instruction => instruction.OpCode.Code == Code.Constrained)
            .Select(instruction => (TypeReference)instruction.Operand)
            .Where(type => ConstrainedCalls.Extracted(type.Resolve().Module, method.Module)).ToArray();
        // Each receiver's interfaces are cataloged from whichever extracted assembly declares them, as resolution
        // requires; an interface outside them is left out, so Lean cannot select an interface-level body past it.
        // A virtual call's catalog holds every class deriving from the slot's class, so Lean can check that
        // the table resolves each one and omits none.
        var hierarchies = method.Body.Instructions.Where(VirtualDispatch.Is)
            .SelectMany(instruction => VirtualDispatch.Hierarchy((MethodReference)instruction.Operand));
        // A type test's class is cataloged so Lean can check it is a pinned class, not an interface.
        var tested = method.Body.Instructions.Where(ObjectTypes.Testable)
            .Select(instruction => (TypeReference)instruction.Operand);
        var types = receivers.Concat(receivers.SelectMany(type => type.Resolve().Interfaces
                .Select(implementation => GenericStructs.Substitute(implementation.InterfaceType,
                    type as GenericInstanceType))
                .Where(implementation => implementation.Resolve() is { } declared &&
                    ConstrainedCalls.Extracted(declared.Module, method.Module))))
            .Concat(hierarchies).Concat(tested)
            .DistinctBy(type => Type(type)).OrderBy(LayoutEvidence.Identity, StringComparer.Ordinal)
            .ThenBy(type => Type(type), StringComparer.Ordinal);
        return List(types.Select(type =>
        {
            var module = type.Resolve().Module;
            var original = (TypeDefinition)Original(module).LookupToken(type.Resolve().MetadataToken);
            GenericInstanceType? owner = null;
            if (type is GenericInstanceType closed)
            {
                owner = new GenericInstanceType(original);
                foreach (var argument in closed.GenericArguments) owner.GenericArguments.Add(argument);
            }
            return $"{{ identity := {Type(type)}, valueType := {Bool(original.IsValueType)}, " +
                $"interfaceType := {Bool(original.IsInterface)}, " +
                $"interfaces := {List(original.Interfaces.Select(implementation =>
                    Type(GenericStructs.Substitute(implementation.InterfaceType, owner))))}, " +
                $"methods := {List(original.Methods.Select(member => DispatchMethod(member, owner)))}, " +
                $"assembly := assembly{Pinned.Index(module)}" + ClassEvidence(original) + " }";
        }));
    }

    // An admitted class's base, when that is an admitted class, and whether it is abstract; virtual dispatch walks
    // these, and other catalog entries keep the defaults.
    static string ClassEvidence(TypeDefinition type)
    {
        if (!ObjectTypes.Is(type)) return "";
        var parent = type.BaseType is { } baseType && ObjectTypes.Is(baseType)
            ? $", base := {ObjectType(baseType)}" : "";
        return parent + (type.IsAbstract ? ", abstractType := true" : "");
    }

    string DispatchMethod(MethodDefinition method, GenericInstanceType? owner)
    {
        // Method type parameters stay `.parameter i`; dispatch closes them at each site's arguments.
        TypeReference Closed(TypeReference type) => owner is null ? type : type switch
        {
            GenericParameter { Type: GenericParameterType.Method } => type,
            GenericParameter => GenericStructs.Substitute(type, owner),
            ArrayType array => new ArrayType(Closed(array.ElementType), array.Rank),
            _ => TypeSubstitution.Components(type, Closed)
        };
        var constraints = method.GenericParameters.Any(parameter => parameter.Attributes != 0 || parameter.HasConstraints)
            ? $", genericParameters := {List(method.GenericParameters.Select(parameter =>
                DeclaredParameterConstraint(parameter, method.GenericParameters.Count)))}" : "";
        var specialization = owner is null ? "" :
            $", owner := {Head(owner)} {Scope(owner.ElementType)} {ClassName(owner.ElementType)}, " +
            $"ownerArguments := {List(owner.GenericArguments.Select(Type))}";
        return
        $"{{ token := {method.MetadataToken.ToUInt32()}, name := {Quote(method.Name)}, " +
        $"hasThis := {Bool(method.HasThis)}, isPublic := {Bool(method.IsPublic)}, " +
        $"isAbstract := {Bool(method.IsAbstract)}, isVirtual := {Bool(method.IsVirtual)}, " +
        $"hasBody := {Bool(method.HasBody)}, genericArity := {method.GenericParameters.Count}{constraints}, " +
        $"explicitThis := {Bool(method.ExplicitThis)}, callingConvention := {(byte)method.CallingConvention}, " +
        $"attributes := {(uint)method.Attributes}, implementation := {(uint)method.ImplAttributes}, " +
        $"returnType := {Type(MethodReturns.Runtime(Closed(method.ReturnType)))}, " +
        $"parameters := {List(method.Parameters.Select(parameter => Parameter(Closed(parameter.ParameterType))))}, " +
        // A slot of any extracted assembly is recorded: dropping one would let a weaker candidate win in Lean.
        $"overrides := {List(method.Overrides
            .Where(slot => PinnedAssemblies.Declares(slot.DeclaringType, method.Module))
            .Select(slot => $"({slot.Resolve().MetadataToken.ToUInt32().ToString(CultureInfo.InvariantCulture)}, " +
                $"{Type(GenericStructs.Substitute(slot.DeclaringType, owner))})"))}{specialization} }}";
    }
}
