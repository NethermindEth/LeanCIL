using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// Class instances the checked heap admits: a reference is an allocation identity, and the
// allocation records the runtime type, with its admitted base classes, that every field access is checked against.
internal static class ObjectTypes
{
    const string Unsupported = "Unsupported class instance type: ";

    /// <summary>A class declared in a pinned assembly, before checking that its shape is admitted.</summary>
    internal static bool Candidate(TypeReference type) =>
        type is not TypeSpecification and not GenericParameter && !type.IsValueType &&
        (type.Scope is ModuleDefinition || PinnedAssemblies.Active?.ModuleOf(type) is not null);

    /// <summary>
    /// An instantiation of a generic class declared in a pinned assembly, before checking that it is closed and that
    /// its definition's shape is admitted.
    /// </summary>
    internal static bool GenericCandidate(TypeReference type) =>
        type is GenericInstanceType { IsValueType: false } generic && Candidate(generic.ElementType);

    /// <summary>
    /// A callvirt with no constrained prefix on a method of a candidate class, or of a candidate generic class
    /// instantiation: a call that checks its receiver for null before entering the callee.
    /// </summary>
    internal static bool ReceiverCall(Instruction call) =>
        call is { OpCode.Code: Code.Callvirt, Operand: MethodReference callee } &&
        call.Previous?.OpCode.Code != Code.Constrained && Owner(callee) is var owner &&
        (Candidate(owner) || GenericCandidate(owner)) && owner.Resolve() is { IsInterface: false };

    // A call graph walk replaces a generic callee by its specialization, which keeps the open declaring type.
    static TypeReference Owner(MethodReference callee) =>
        callee is MethodDefinition specialized ? MethodSpecialization.DeclaringType(specialized) : callee.DeclaringType;

    /// <summary>The type is an admitted class instance type.</summary>
    internal static bool Is(TypeReference type)
    {
        if (!Candidate(type)) return false;
        try { Validate(type); return true; }
        catch (InvalidDataException) { return false; }
    }

    /// <summary>
    /// The type is a closed instantiation of a generic class whose definition has an admitted shape. Its instances
    /// are object references like those of an admitted class. Only the receiver of a specialized instance method
    /// holds one: no field access, construction, type test or virtual call on it is admitted.
    /// </summary>
    internal static bool ClosedGeneric(TypeReference type)
    {
        if (!GenericCandidate(type) || type.ContainsGenericParameter) return false;
        try { ValidateGeneric(type); return true; }
        catch (InvalidDataException) { return false; }
    }

    /// <summary>
    /// The receiver of an instance method is an object reference: its declaring type, closed for a specialization,
    /// is an admitted class, a closed generic class or, for an untouched definition, the generic class whose closed
    /// instantiations are admitted.
    /// </summary>
    internal static bool ObjectReceiver(MethodDefinition method)
    {
        if (!method.HasThis) return false;
        var owner = MethodSpecialization.DeclaringType(method);
        if (Is(owner) || ClosedGeneric(owner)) return true;
        if (owner is not TypeDefinition { HasGenericParameters: true } || !Candidate(owner)) return false;
        try { ValidateGeneric(owner); return true; }
        catch (InvalidDataException) { return false; }
    }

    /// <summary>
    /// Rejects a candidate class whose instances the heap model cannot represent, naming why. A class derives from
    /// System.Object or System.Exception directly or through admitted classes; an abstract class is admitted as a
    /// type, never constructed.
    /// </summary>
    internal static TypeDefinition Validate(TypeReference type)
    {
        if (!Candidate(type)) throw new InvalidDataException(Unsupported + type.FullName);
        var definition = type.Resolve() ?? throw new InvalidDataException("Unresolved class: " + type.FullName);
        if (definition.HasGenericParameters && !definition.IsInterface)
            throw new InvalidDataException(Unsupported + type.FullName +
                "\n  A generic class is modelled only as the closed receiver of its specialized instance methods.");
        return Shape(type, definition);
    }

    /// <summary>
    /// Rejects a generic class whose closed instances the heap model cannot represent as receivers, naming why. The
    /// type is a closed instantiation or, for an untouched definition's evidence, the generic definition itself. Its
    /// definition has the shape <see cref="Validate"/> admits, deriving from System.Object or a non-generic admitted
    /// class.
    /// </summary>
    internal static TypeDefinition ValidateGeneric(TypeReference type)
    {
        var element = type is GenericInstanceType instance ? instance.ElementType : type;
        if (!Candidate(element) || type.IsValueType || type is TypeSpecification and not GenericInstanceType)
            throw new InvalidDataException(Unsupported + type.FullName);
        var definition = element.Resolve() ?? throw new InvalidDataException("Unresolved class: " + type.FullName);
        if (!definition.HasGenericParameters ||
            type is GenericInstanceType closed && (closed.ContainsGenericParameter ||
                closed.GenericArguments.Count != definition.GenericParameters.Count))
            throw new InvalidDataException(Unsupported + type.FullName +
                "\n  Only a generic class closed over all its type arguments is modelled.");
        return Shape(type, definition);
    }

    // The checks a class definition passes whether or not it is generic.
    static TypeDefinition Shape(TypeReference type, TypeDefinition definition)
    {
        if (definition.IsInterface)
            throw new InvalidDataException(Unsupported + type.FullName +
                "\n  Interface-typed values need interface dispatch, which is not modelled (#477). A parameter of an " +
                "interface outside the extraction can be called through --assume-interface-contract.");
        if (definition.IsExplicitLayout)
            throw new InvalidDataException(Unsupported + type.FullName +
                "\n  Explicit class layout is not modelled.");
        if (definition.Methods.Any(method => method.Name == "Finalize" && method.IsVirtual &&
                !method.HasParameters && method.ReturnType.MetadataType == MetadataType.Void))
            throw new InvalidDataException(Unsupported + type.FullName +
                "\n  A finalizer runs outside the extracted call graph.");
        var parent = definition.BaseType ?? throw new InvalidDataException(Unsupported + type.FullName);
        if (IsObjectRoot(parent) || IsExceptionRoot(parent))
            return definition;
        if (!Candidate(parent))
            throw new InvalidDataException(Unsupported + type.FullName +
                "\n  Only classes deriving from System.Object or System.Exception through admitted classes are " +
                "modelled; " + parent.FullName + " is not one.");
        try { Validate(parent); }
        catch (InvalidDataException error)
        {
            throw new InvalidDataException(Unsupported + type.FullName + "\n  Its base class is not admitted: " +
                error.Message.Replace("\n", "\n  ", StringComparison.Ordinal), error);
        }
        return definition;
    }

    /// <summary>
    /// The admitted base classes of an admitted class or generic receiver class, nearest first, excluding
    /// System.Object. A System.Exception base retains its System.Runtime reference.
    /// </summary>
    internal static TypeReference[] Bases(TypeReference type)
    {
        if (IsStringDefinition(type)) return [];
        var bases = new List<TypeReference>();
        // Validation checks the entire lineage, including the assembly identity of its root.
        var definition = type is GenericInstanceType or TypeDefinition { HasGenericParameters: true }
            ? ValidateGeneric(type) : Validate(type);
        for (var parent = definition.BaseType; parent is not null && !IsObjectRoot(parent);
            parent = IsExceptionRoot(parent) ? null : parent.Resolve().BaseType)
            bases.Add(parent);
        return [.. bases];
    }

    static readonly TypeLevel ObjectName = new(MetadataName.OfText("System"), MetadataName.OfText("Object"));
    static readonly TypeLevel ExceptionName = new(MetadataName.OfText("System"), MetadataName.OfText("Exception"));

    static bool IsObjectRoot(TypeReference type) =>
        type is not TypeSpecification && type.Name == "Object" &&
        IdentityRows.TopLevelMatches(type, ObjectName, PlatformAssemblies.SystemRuntime);

    /// <summary>
    /// The System.Exception reference a pinned class's lineage may end at. Its fields are CoreLib's, which the bound
    /// <c>Exception(string)</c> constructor rows carry, so only a base call to that constructor initialises them.
    /// </summary>
    internal static bool IsExceptionRoot(TypeReference type) =>
        type is not TypeSpecification && type.Name == "Exception" &&
        IdentityRows.TopLevelMatches(type, ExceptionName, PlatformAssemblies.SystemRuntime);

    /// <summary>
    /// The instance fields CoreLib's System.Exception declares before a derived class's own; the kernel recounts them
    /// from the carried CoreLib rows.
    /// </summary>
    internal const int ExceptionFieldCount = 14;

    /// <summary>The slots of an admitted class's lineage that no pinned field definition names.</summary>
    internal static int InheritedSlots(TypeReference type) =>
        Bases(type) is [.., var root] && IsExceptionRoot(root) ? ExceptionFieldCount : 0;

    /// <summary>
    /// The pinned instance fields of an admitted class in model order: its bases' fields first, farthest base
    /// first, then its own in declaration order. Each takes one 8-byte slot after <see cref="InheritedSlots"/>, so a
    /// derived instance extends its base's layout.
    /// </summary>
    internal static FieldDefinition[] Fields(TypeReference type) =>
        [.. Bases(type).Where(owner => !IsExceptionRoot(owner)).Reverse().Append(type).SelectMany(owner =>
            MetadataValidation.Fields(owner).Select(field => field.Definition))];

    /// <summary>
    /// The class expression of an admitted base: System.Exception as the CoreLib definition its carried rows name.
    /// </summary>
    internal static string BaseType(TypeReference type) => IsExceptionRoot(type)
        ? $".object {GenericEvidence.Quote(BaseScope(type))} {GenericEvidence.ClassName(type)}"
        : GenericEvidence.ObjectType(type);

    /// <summary>The assembly a base's class name is scoped by: CoreLib for System.Exception.</summary>
    internal static string BaseScope(TypeReference type) =>
        IsExceptionRoot(type) ? PlatformAssemblies.CoreLibrary.ToDisplay() : LayoutEvidence.Scope(type);

    /// <summary>
    /// The string class referenced through System.Runtime or defined in its pinned CoreLib image.
    /// </summary>
    internal static bool IsString(TypeReference type) =>
        type is not TypeSpecification && type.FullName == "System.String" &&
        (RuntimeModels.ExactScope(type, PlatformAssemblies.SystemRuntime) || IsStringDefinition(type));

    // The metadata receiver for CoreLib string methods has no base slots before its own fields.
    internal static bool IsStringDefinition(TypeReference type) =>
        type is TypeDefinition { FullName: "System.String", BaseType: TypeDefinition parent } &&
        parent.Module == type.Module && IsObjectDefinition(parent);

    // The ECMA object element type resolves to this root TypeDef inside CoreLib itself.
    static bool IsObjectDefinition(TypeReference type) =>
        type is TypeDefinition { FullName: "System.Object", BaseType: null } &&
        PinnedAssemblies.Active is { } pins &&
        AssemblyName.OfScope(type, pins.IdentityMetadata(type.Module)) == PlatformAssemblies.CoreLibrary;

    /// <summary>
    /// Object roots include admitted classes, closed generic classes, CoreLib Object, strings,
    /// supported shared array pools and lists.
    /// </summary>
    internal static bool Reference(TypeReference type) =>
        ExternalEffects.Active?.Opaque(type) == true ||
        Is(type) || ClosedGeneric(type) || IsString(type) || IsObjectDefinition(type) || ArrayPools.Reference(type) ||
        Lists.Reference(type) || InterfaceAssumptions.Opaque(type);

    /// <summary>
    /// Class, string, pool, list and opaque receiver handles live in roots without addressable byte storage.
    /// </summary>
    internal static bool Rooted(TypeReference type) =>
        Candidate(type) || GenericCandidate(type) || IsString(type) || ArrayPools.Reference(type) ||
        Lists.Reference(type) || InterfaceAssumptions.Opaque(type);

    /// <summary>
    /// A class, interface or delegate type outside the model, such as <c>string</c>, a generic or library class:
    /// a field of this type holds a reference the model can copy, compare and test for null but never dereference,
    /// since no admitted operation accepts the type as an owner, argument, local or result. A closed generic class is
    /// admitted only as a receiver, through which no field is accessed.
    /// </summary>
    internal static bool Opaque(TypeReference type) =>
        !type.IsValueType && type is GenericInstanceType or not (TypeSpecification or GenericParameter) &&
        !Is(type);

    /// <summary>
    /// The checked operation for <c>ldfld</c> or <c>stfld</c> of an integer, class-typed, class-array, value-array
    /// or struct-typed field of a class instance, at the model offset of its slot, and for <c>ldflda</c> of a
    /// struct-typed one. A class-typed field, admitted or opaque, or a field holding an array of a class holds an
    /// object reference in its slot, never in bytes; a value-array field holds the origin of a whole array of its
    /// element type there, a struct element taking its width from the target architecture in
    /// <paramref name="layouts"/>; a struct-typed field holds the start of its own allocation of the struct's size.
    /// </summary>
    internal static ClassViews.FieldOperation FieldOperation(FieldReference field, FieldDefinition resolved,
        bool store, bool address, MetadataValidation.LayoutContext layouts)
    {
        var owner = field.DeclaringType;
        Validate(owner);
        var type = resolved.FieldType;
        if (StructField(type, layouts))
            return new(store, GenericEvidence.ObjectType(owner), FieldSlot * layouts.ClassFieldIndex(owner, resolved),
                ClassViews.FieldKind.Aggregate, layouts.Size(type), false, null);
        if (address && ExternalEffects.Active is null)
            throw new InvalidDataException("Unsupported field address on a class instance: " + field.FullName +
                "\n  Only a struct-typed field has storage of its own; the model chooses the offsets of other " +
                "class fields, so no address may observe them.");
        var holdsReference = !type.IsValueType && type is not PointerType and not FunctionPointerType;
        var valueArray = Arrays.Of(type, layouts.Architecture);
        if (holdsReference && !Is(type) && !Opaque(type) && !ReferenceArrays.Is(type) && valueArray is null)
            throw new InvalidDataException("Unsupported reference-typed field: " + field.FullName +
                "\n  Only fields holding class instances, arrays of classes or single-dimensional arrays of " +
                "reference-free value types are modelled; " + type.FullName +
                " is another array, a generic parameter or a modified type.");
        var offset = FieldSlot * layouts.ClassFieldIndex(owner, resolved);
        if (valueArray is not null)
            return new(store, GenericEvidence.ObjectType(owner), offset, ClassViews.FieldKind.Array,
                null, false, valueArray);
        if (holdsReference)
            return new(store, GenericEvidence.ObjectType(owner), offset,
                ClassViews.FieldKind.Reference, null, false, null);
        int width;
        try { width = MetadataValidation.PrimitiveWidth(type); }
        catch (InvalidDataException)
        {
            throw new InvalidDataException("Unsupported class instance field type: " + field.FullName +
                "\n  Only integer, Boolean, Char and enum fields of class instances are modelled.");
        }
        var signed = EnumTypes.Storage(type).FullName is "System.SByte" or "System.Int16";
        return new(store, GenericEvidence.ObjectType(owner), offset, ClassViews.FieldKind.Word, width,
            !store && signed, null);
    }

    /// <summary>The emitted list of an admitted class's base classes, nearest first.</summary>
    internal static string BaseList(TypeReference type) =>
        LeanText.ClassList(Bases(type).Select(BaseType));

    /// <summary>
    /// A field type that gets its own zeroed allocation in a class instance: a non-generic, reference-free struct
    /// of this extraction's layouts that is not byref-like.
    /// </summary>
    internal static bool StructField(TypeReference type, MetadataValidation.LayoutContext layouts) =>
        type is not TypeSpecification and not GenericParameter && type.IsValueType && !EnumTypes.IsEnum(type) &&
        layouts.IsLayout(type) && !layouts.IsImported(type) && !MetadataValidation.IsByRefLike(type) &&
        Sized(type, layouts);

    // A struct holding a reference, or otherwise outside the layout model, has no storage of its own.
    static bool Sized(TypeReference type, MetadataValidation.LayoutContext layouts)
    {
        try { return layouts.Size(type) > 0; }
        catch (InvalidDataException) { return false; }
    }

    /// <summary>
    /// A concrete class allocation includes its base classes, one slot per inherited or declared instance field, and
    /// the model index and struct size of each struct-typed field, which gets an allocation of its own.
    /// </summary>
    internal static (string[] Bases, int Size, (int Index, int Size)[] Structs) AllocationOf(
        MethodDefinition constructor, MetadataValidation.LayoutContext layouts)
    {
        var owner = Validate(constructor.DeclaringType);
        if (owner.IsAbstract)
            throw new InvalidDataException("Unsupported construction of an abstract class: " + owner.FullName +
                "\n  newobj of an abstract class fails at run time; only its derived classes have instances.");
        var structs = StructFields(owner, layouts).Select(entry => (entry.Index, layouts.Size(entry.Type))).ToArray();
        var size = FieldSlot * (InheritedSlots(owner) + Fields(owner).Length);
        return ([.. Bases(owner).Select(BaseType)], size, structs);
    }

    /// <summary>The model index and type of each instance field of a class that has storage of its own.</summary>
    internal static (int Index, TypeReference Type)[] StructFields(TypeReference owner,
        MetadataValidation.LayoutContext layouts)
    {
        var inherited = InheritedSlots(owner);
        return [.. Fields(owner).Select((field, index) => (inherited + index, field.FieldType))
            .Where(entry => StructField(entry.FieldType, layouts))];
    }

    /// <summary>
    /// A castclass or isinst of an admitted class other than System.Object, which an instance's recorded lineage
    /// decides.
    /// </summary>
    internal static bool Testable(Instruction instruction) =>
        instruction is { OpCode.Code: Code.Castclass or Code.Isinst, Operand: TypeReference target } &&
        target.FullName != "System.Object" && Is(target);

    /// <summary>
    /// The checked type test for castclass (throwing InvalidCastException) or isinst (giving null) of an admitted
    /// class. An instance records only its own and its admitted base classes, so a test against an interface or
    /// System.Object is rejected, naming why.
    /// </summary>
    internal static void ValidateTestOperand(Instruction instruction)
    {
        var target = (TypeReference)instruction.Operand;
        var site = $"Unsupported type test: {instruction.OpCode.Name} {target.FullName}\n  ";
        if (target.FullName == "System.Object")
            throw new InvalidDataException(site +
                "Every instance is a System.Object, which the model does not record.");
        if (target.Resolve() is { IsInterface: true })
            throw new InvalidDataException(site +
                "Interface type tests need the interfaces an instance implements, which the model does not record.");
        if (!Candidate(target))
            throw new InvalidDataException(site +
                "Only classes of the pinned assemblies are tested; their instances record their class lineage.");
        try { Validate(target); }
        catch (InvalidDataException error)
        {
            throw new InvalidDataException(
                site + error.Message.Replace("\n", "\n  ", StringComparison.Ordinal), error);
        }
    }

    // Matches `CIL.objectFieldSlot`, which Lean uses to recheck every emitted offset.
    internal const int FieldSlot = 8;
}
