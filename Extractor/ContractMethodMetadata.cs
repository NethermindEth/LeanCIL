using System.Globalization;
using System.Text;
using Mono.Cecil;

namespace Nethermind.LeanCIL;

// An atom carries the head kind its definition states; other kinds carry TypeHead.None.
internal sealed record ContractType(string Kind, string Scope, string Name, ContractType? Element = null,
    TypeHead Head = TypeHead.None)
{
    internal static ContractType Read(TypeReference type)
    {
        ContractMethodMetadata.RejectModifiers(type);
        if (type is ByReferenceType reference) return new("byref", "", "", Read(reference.ElementType));
        if (ContractMethodMetadata.PrimitiveSpan(type) is { } span)
            return new("span", TypeTests.RuntimeScope, span.ElementType.FullName, Read(span.GenericArguments[0]));
        if (type is TypeSpecification or GenericParameter)
            throw new InvalidDataException("Unsupported imported signature type: " + type.FullName);
        if (type.MetadataType == MetadataType.Void) RuntimeModels.ValidateTypeIdentity(type, type.Module);
        return type.MetadataType == MetadataType.Void ? new("void", "", "") :
            new("atom", LayoutEvidence.Scope(type), type.FullName, Head: GenericEvidence.HeadKind(type));
    }

    // A runtime primitive has one Lean form; the wire format keeps its scope and full name.
    string? RuntimePrimitive => Scope == TypeTests.RuntimeScope &&
        PrimitiveType.All.FirstOrDefault(primitive => primitive.ToDisplay() == Name) is { } primitive
            ? $".primitive {primitive.ToLean()}" : null;

    internal string Lean => Kind switch
    {
        "void" => ".void",
        "object" when Scope == TypeTests.RuntimeScope && Name == "System.Object" =>
            $".object {GenericEvidence.ScopeTerm(Scope)} {IdentityText.Quote(Name)}",
        "atom" when Head != TypeHead.None =>
            RuntimePrimitive ?? $".atom {IdentityText.Quote(Scope)} {IdentityText.Quote(Name)} {Head.ToLean()}",
        "byref" when Element is not null => ".byref (" + Element.Lean + ")",
        "span" when Element is not null =>
            $".apply (.constructor {GenericEvidence.ScopeTerm(Scope)} {IdentityText.Quote(Name)}) ({Element.Lean})",
        _ => throw new InvalidDataException("Invalid imported type metadata.")
    };
}

internal sealed record ContractMethodSignature(ContractType Owner, string Name, ContractType[] Arguments,
    ContractType ReturnType, ContractType[] Parameters, int[] ParameterAttributes)
{
    internal static ContractMethodSignature Of(MethodReference reference, MethodDefinition definition,
        IReadOnlyList<TypeReference> arguments) => new(ContractType.Read(reference.DeclaringType), definition.Name,
        arguments.Select(ContractType.Read).ToArray(), ContractType.Read(CallReturnType.Resolve(reference)),
        CallReturnType.Parameters(reference).Select(ContractType.Read).ToArray(),
        definition.Parameters.Select(parameter => (int)parameter.Attributes).ToArray());

    internal string Lean
    {
        get
        {
            var owner = $"owner := {Owner.Lean}, name := {IdentityText.Quote(Name)}";
            var arguments = string.Join(", ", Arguments.Select(type => type.Lean));
            var parameters = string.Join(", ", Parameters.Select(type => type.Lean));
            var signature = $"arguments := [{arguments}], returnType := {ReturnType.Lean}";
            return $$"""{ {{owner}}, {{signature}}, parameters := [{{parameters}}] }""";
        }
    }
}

internal static class ContractMethodMetadata
{
    // Exception data naming the shape a rejection found, so a report can drop its restatements.
    internal const string ModifiedTypeKey = "Nethermind.LeanCIL.ModifiedType";
    internal const string InstantiationKey = "Nethermind.LeanCIL.Instantiation";

    static InvalidDataException Shape(string message, string key, string value)
    {
        InvalidDataException error = new(message);
        error.Data[key] = value;
        return error;
    }

    internal static void ValidatePublished(ContractMethodSignature signature, string[] arguments, int count, bool returned)
    {
        if (signature.Owner is null || signature.Owner.Kind != "atom" || string.IsNullOrWhiteSpace(signature.Name) ||
            signature.Arguments is null || signature.Parameters is null || signature.ReturnType is null ||
            signature.ParameterAttributes is null || signature.Parameters.Length != count ||
            signature.ParameterAttributes.Length != count || signature.Arguments.Length != arguments.Length ||
            (signature.ReturnType.Kind != "void") != returned || arguments.Any(string.IsNullOrWhiteSpace))
            throw new InvalidDataException("Invalid typed contract signature.");
        foreach (ContractType type in signature.Parameters.Concat(signature.Arguments).Append(signature.Owner).Append(signature.ReturnType))
            ValidateType(type);
        for (int index = 0; index < arguments.Length; index++)
            if (signature.Arguments[index].Kind != "atom" || signature.Arguments[index].Name != arguments[index])
                throw new InvalidDataException("Contract argument names differ from their scoped signature.");
        // Importers bind only primitive arguments, so an entry closed over its own value type cannot be published.
        if (!arguments.All(PrimitiveName))
            throw new InvalidDataException("Contract type arguments require exact scoped primitive integers.");
    }

    internal static void ValidateType(ContractType type)
    {
        if (type is not null && type.Kind == "span")
        {
            if (type.Scope != TypeTests.RuntimeScope || type.Name is not ("System.Span`1" or "System.ReadOnlySpan`1") ||
                type.Head != TypeHead.None || type.Element is not { Kind: "atom" } element ||
                element.Scope != TypeTests.RuntimeScope || !PrimitiveName(element.Name))
                throw new InvalidDataException("Invalid imported type metadata.");
            ValidateType(element);
            return;
        }
        if (type is null || type.Kind is not ("atom" or "byref" or "void") ||
            (type.Kind == "atom" && (string.IsNullOrWhiteSpace(type.Scope) || string.IsNullOrWhiteSpace(type.Name) ||
                type.Element is not null || type.Head == TypeHead.None || !Enum.IsDefined(type.Head))) ||
            (type.Kind != "atom" && (type.Scope != "" || type.Name != "" || type.Head != TypeHead.None)) ||
            (type.Kind == "void" && type.Element is not null) || (type.Kind == "byref" && type.Element is null))
            throw new InvalidDataException("Invalid imported type metadata.");
        if (type.Element is not null) ValidateType(type.Element);
    }

    internal sealed record Selection(MethodDefinition Definition, MethodDefinition Closed, MethodReference Reference,
        TypeReference[] Arguments, string Identity)
    {
        internal ContractMethodSignature Signature => ContractMethodSignature.Of(Reference, Definition, Arguments);
        internal string[] ArgumentNames => Arguments.Select(type => type.FullName).ToArray();
    }

    internal static void RejectModifiers(TypeReference type)
    {
        if (type is RequiredModifierType or OptionalModifierType)
            throw Shape("Custom modifiers are unsupported in typed contract signatures: " + type.FullName,
                ModifiedTypeKey, type.FullName);
        if (type is GenericInstanceType generic)
            foreach (TypeReference argument in generic.GenericArguments) RejectModifiers(argument);
        if (type is TypeSpecification specification) RejectModifiers(specification.ElementType);
    }

    // Imported and exported signatures admit no modifier: their methods are static and non-virtual.
    internal static void RejectModifiers(MethodReference method) => RejectModifiers(method, selected: false);

    // A selected method may carry `modreq(InAttribute)` on a by-reference parameter or a closed by-reference
    // return and `modreq(IsExternalInit)` on a void return, and nowhere else.
    static void RejectModifiers(MethodReference method, bool selected)
    {
        RejectModifiers(method.DeclaringType);
        if (selected && !InitAccessors.Is(method.ReturnType) &&
            InReferences.ReadOnlyReturn(method.ReturnType) is null && InReferences.Modified(method.ReturnType))
            throw Shape("Custom modifiers are unsupported in method returns, except " +
                "modreq(System.Runtime.CompilerServices.IsExternalInit) directly on System.Void and System.Runtime's " +
                "modreq(InAttribute) directly on a closed by-reference return: " +
                method.ReturnType.FullName, ModifiedTypeKey, method.ReturnType.FullName);
        if (!selected) RejectModifiers(method.ReturnType);
        foreach (ParameterDefinition parameter in method.Parameters)
        {
            if (selected && InReferences.Is(parameter.ParameterType)) continue;
            if (selected && InReferences.Modified(parameter.ParameterType))
                throw Shape("Custom modifiers are unsupported in method signatures, except " +
                    "System.Runtime's modreq(InAttribute) directly on a by-reference parameter: " +
                    parameter.ParameterType.FullName, ModifiedTypeKey, parameter.ParameterType.FullName);
            RejectModifiers(parameter.ParameterType);
        }
        if (method is GenericInstanceMethod generic)
            foreach (TypeReference argument in generic.GenericArguments) RejectModifiers(argument);
    }

    /// <summary>A <c>Span&lt;T&gt;</c> or <c>ReadOnlySpan&lt;T&gt;</c> of a primitive integer <c>T</c>, which crosses
    /// an import boundary as one span value; null for any other type.</summary>
    internal static GenericInstanceType? PrimitiveSpan(TypeReference type) =>
        type is GenericInstanceType span && OpenSpan(span) && Primitive(span.GenericArguments[0]) ? span : null;

    static bool OpenSpan(GenericInstanceType span) =>
        RuntimeModels.ExactScope(span.ElementType, PlatformAssemblies.SystemRuntime) &&
        span.ElementType.FullName is "System.Span`1" or "System.ReadOnlySpan`1" && span.GenericArguments.Count == 1;

    internal static bool Primitive(TypeReference type) => type is not TypeSpecification &&
        RuntimeModels.ExactScope(type, PlatformAssemblies.SystemRuntime) && type.IsValueType &&
        PrimitiveName(type.FullName);

    internal static bool PrimitiveName(string name) => name is
        "System.SByte" or "System.Byte" or "System.Boolean" or "System.Int16" or "System.UInt16" or
        "System.Char" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or
        "System.IntPtr" or "System.UIntPtr";

    // An entry may also close over a non-generic value type of its own module; specialization validates its layout.
    static TypeReference EntryArgument(ModuleDefinition module, string name)
    {
        if (Primitive(module, name) is { } primitive) return primitive;
        // `Type, Assembly` names a value type of a pinned reference by simple or full assembly name.
        int separator = name.IndexOf(", ", StringComparison.Ordinal);
        if (separator > 0)
        {
            string assembly = name[(separator + 2)..];
            var owner = PinnedAssemblies.Active?.References.Select(reference => reference.Module)
                .Where(candidate => candidate.Assembly.Name.Name == assembly ||
                    candidate.Assembly.Name.FullName == assembly).ToArray() ?? [];
            if (owner.Length != 1)
                throw new InvalidDataException(
                    "Closed entry type argument names no single pinned --reference assembly: " + name);
            if (owner[0].GetType(name[..separator]) is not
                { IsValueType: true, HasGenericParameters: false } referenced)
                throw new InvalidDataException("Closed entry type argument is not a non-generic value type of " +
                    owner[0].Assembly.Name.FullName + ": " + name);
            return referenced;
        }
        return module.GetType(name) is { IsValueType: true, HasGenericParameters: false } local
            ? local : throw new InvalidDataException(
                "Closed entry type arguments require a primitive integer, a non-generic value type " +
                "of the selected module, or `Type, Assembly` for a pinned reference: " + name);
    }

    static TypeReference? Primitive(ModuleDefinition module, string name) => name switch
    {
        "System.SByte" => module.TypeSystem.SByte, "System.Byte" => module.TypeSystem.Byte,
        "System.Boolean" => module.TypeSystem.Boolean, "System.Int16" => module.TypeSystem.Int16,
        "System.UInt16" => module.TypeSystem.UInt16, "System.Char" => module.TypeSystem.Char,
        "System.Int32" => module.TypeSystem.Int32, "System.UInt32" => module.TypeSystem.UInt32,
        "System.Int64" => module.TypeSystem.Int64, "System.UInt64" => module.TypeSystem.UInt64,
        "System.IntPtr" => module.TypeSystem.IntPtr, "System.UIntPtr" => module.TypeSystem.UIntPtr,
        _ => null
    };

    internal static Selection Select(ModuleDefinition module, string selector, string[] arguments, string architecture)
    {
        (MethodDefinition definition, TypeReference[] types) = Resolve(module, selector, arguments);
        return Entry(definition, types, architecture);
    }

    /// <summary>The method a selector names and its closed type arguments, before its shape is checked.</summary>
    internal static (MethodDefinition Definition, TypeReference[] Arguments) Resolve(ModuleDefinition module,
        string selector, string[] arguments) =>
        (MethodSelector.Resolve(module, selector), arguments.Select(name => EntryArgument(module, name)).ToArray());

    /// <summary>The resolved method closed as an entry; rejects shapes no entry may have.</summary>
    internal static Selection Entry(MethodDefinition definition, TypeReference[] arguments, string architecture) =>
        Instantiate(definition, arguments, architecture, entry: true);

    static Selection Instantiate(MethodDefinition definition, TypeReference[] arguments, string architecture,
        bool entry = false)
    {
        RejectModifiers(definition, selected: true);
        ModifierTwins.Reject(definition);
        // An entry may be a member of a generic type: method arguments come first, then the owner's.
        int ownerArity = definition.DeclaringType.GenericParameters.Count;
        if ((ownerArity != 0 && !entry) || definition.GenericParameters.Count + ownerArity != arguments.Length)
            throw Shape("Contract method requires an exact closed generic instantiation." +
                (ownerArity == 0 || !entry ? "" :
                    $"\n  Pass {definition.GenericParameters.Count} method type argument(s) " +
                    $"followed by {ownerArity} for {definition.DeclaringType.FullName}."),
                InstantiationKey, definition.FullName);
        // Imported calls bind across assemblies, so only an entry may close over its own module's value types.
        if (arguments.Any(type => !Primitive(type) && !(entry && type.IsValueType &&
                (type.Module == definition.Module || PinnedAssemblies.Active?.ModuleOf(type) is not null))))
            throw new InvalidDataException("Contract type arguments require exact scoped primitive integers.");
        if (arguments.Length == 0)
            return new(definition, definition, definition, [], definition.Module.Assembly.Name.FullName + "::" + definition.FullName);
        MethodReference reference = Closed(definition, arguments);
        MethodDefinition closed = new MethodSpecialization(definition.Module, architecture).Instantiate(reference);
        var identity = GenericIdentity(definition, arguments, entry, closed.Name, closed.ReturnType,
            closed.Parameters.Select(parameter => parameter.ParameterType));
        return new(definition, closed, reference, arguments, identity);
    }

    /// <summary>The closed identity of a dead static MethodSpec whose owner has no carried definition.</summary>
    internal static string UnlinkedIdentity(GenericInstanceMethod method)
    {
        var member = method.ElementMethod;
        var arguments = method.GenericArguments;
        RejectModifiers(method);
        bool Scalar(TypeReference type) => Primitive(type) ||
            type is GenericParameter { Type: GenericParameterType.Method } parameter &&
            (uint)parameter.Position < (uint)arguments.Count;
        bool scalarSignature = (member.ReturnType.MetadataType == MetadataType.Void || Scalar(member.ReturnType)) &&
            member.Parameters.All(parameter => Scalar(parameter.ParameterType));
        if (member.HasThis || member.ExplicitThis || member.CallingConvention != MethodCallingConvention.Generic ||
            member.DeclaringType is TypeSpecification || member.DeclaringType.HasGenericParameters ||
            arguments.Count == 0 || arguments.Count != member.GenericParameters.Count ||
            !arguments.All(Primitive) || !scalarSignature)
            throw new InvalidDataException("Unsupported unreachable external generic call: " + method.FullName);
        var name = member.Name + "<" + string.Join(",", arguments.Select(argument => argument.FullName)) + ">";
        return GenericIdentity(member, arguments, false, name, CallReturnType.Resolve(method),
            CallReturnType.Parameters(method));
    }

    static string GenericIdentity(MethodReference definition, IEnumerable<TypeReference> arguments, bool entry,
        string name, TypeReference result, IEnumerable<TypeReference> parameters)
    {
        // Scalar certificates read the closed return and parameter types from the identity.
        // Keep definition and scoped argument keys before the parameter list.
        string definitionKey = Convert.ToHexString(Encoding.UTF8.GetBytes(DefinitionKey(definition, entry)));
        StringBuilder identity = new(LayoutEvidence.Scope(definition.DeclaringType) + "::" + result.FullName + " " +
            definition.DeclaringType.FullName + "::" + name + "|definition|" + definitionKey + "|arguments|");
        foreach (TypeReference argument in arguments)
        {
            string scoped = OpenType(argument);
            identity.Append(Part(scoped));
        }
        identity.Append('(').AppendJoin(',', parameters.Select(parameter => parameter.FullName)).Append(')');
        return identity.ToString();
    }

    // The closed reference a call site would spell: the owner closed over the trailing arguments.
    static MethodReference Closed(MethodDefinition definition, TypeReference[] arguments)
    {
        int methodArity = definition.GenericParameters.Count;
        MethodReference member = definition;
        if (definition.DeclaringType.HasGenericParameters)
        {
            GenericInstanceType owner = new(definition.DeclaringType);
            foreach (TypeReference argument in arguments.Skip(methodArity)) owner.GenericArguments.Add(argument);
            member = new MethodReference(definition.Name, definition.ReturnType, owner)
            {
                HasThis = definition.HasThis, ExplicitThis = definition.ExplicitThis,
                CallingConvention = definition.CallingConvention
            };
            foreach (ParameterDefinition parameter in definition.Parameters)
                member.Parameters.Add(new ParameterDefinition(parameter.ParameterType));
            foreach (GenericParameter parameter in definition.GenericParameters)
                member.GenericParameters.Add(new GenericParameter(parameter.Name, member));
        }
        if (methodArity == 0) return member;
        GenericInstanceMethod generic = new(member);
        foreach (TypeReference argument in arguments.Take(methodArity)) generic.GenericArguments.Add(argument);
        return generic;
    }

    internal static Selection ResolveImported(MethodReference reference, ModuleDefinition selected, string architecture)
    {
        RejectModifiers(reference);
        MethodReference open = reference is GenericInstanceMethod generic ? generic.ElementMethod : reference;
        if (open.DeclaringType is TypeSpecification || open.DeclaringType.HasGenericParameters || open.HasThis || open.ExplicitThis ||
            (open.CallingConvention & ~MethodCallingConvention.Generic) != MethodCallingConvention.Default)
            throw new InvalidDataException("Unsupported typed contract declaring type or calling convention.");
        OpenType(open.ReturnType);
        foreach (ParameterDefinition parameter in open.Parameters) OpenType(parameter.ParameterType);
        MethodDefinition[] matches = selected.GetTypes().Where(type => type.FullName == open.DeclaringType.FullName)
            .SelectMany(type => type.Methods).Where(method => method.Name == open.Name &&
                method.GenericParameters.Count == open.GenericParameters.Count && SameSignature(method, open)).ToArray();
        if (matches.Length != 1) throw new InvalidDataException("Contract definition not present or ambiguous: " + reference.FullName);
        TypeReference[] arguments = reference is GenericInstanceMethod instance ? instance.GenericArguments.ToArray() : [];
        Selection result = Instantiate(matches[0], arguments, architecture);
        if (OpenType(CallReturnType.Resolve(reference)) != OpenType(result.Closed.ReturnType) ||
            !CallReturnType.Parameters(reference).Select(OpenType).SequenceEqual(result.Closed.Parameters.Select(parameter => OpenType(parameter.ParameterType))))
            throw new InvalidDataException("Contract exact closed signature mismatch.");
        return result;
    }

    static bool SameSignature(MethodDefinition definition, MethodReference reference)
    {
        // An overload of the selected method whose signature this importer cannot express is not
        // the selected method, so it must not reject the call.
        if (definition.Parameters.Count != reference.Parameters.Count || !Expressible(definition)) return false;
        RejectModifiers(definition);
        return definition.HasThis == reference.HasThis && definition.ExplicitThis == reference.ExplicitThis &&
            definition.CallingConvention == reference.CallingConvention &&
            OpenType(definition.ReturnType) == OpenType(reference.ReturnType) &&
            definition.Parameters.Select(parameter => OpenType(parameter.ParameterType)).SequenceEqual(
                reference.Parameters.Select(parameter => OpenType(parameter.ParameterType)), StringComparer.Ordinal);
    }

    static bool Expressible(MethodDefinition definition)
    {
        try
        {
            RejectModifiers(definition);
            OpenType(definition.ReturnType);
            foreach (ParameterDefinition parameter in definition.Parameters) OpenType(parameter.ParameterType);
            return true;
        }
        catch (InvalidDataException) { return false; }
    }

    static string DefinitionKey(MethodReference definition, bool entry)
    {
        Func<TypeReference, string> parameterKey = entry ? EntryParameter : OpenParameter;
        Func<TypeReference, string> returnKey = entry ? EntryReturn : OpenReturn;
        StringBuilder key = new("contract-definition-v1:");
        string owner = Part(LayoutEvidence.Scope(definition.DeclaringType)) + Part(definition.DeclaringType.FullName);
        key.Append(Part(owner)).Append(Part(definition.Name))
            .Append(Part(definition.GenericParameters.Count.ToString(CultureInfo.InvariantCulture)))
            .Append(Part(((byte)definition.CallingConvention).ToString(CultureInfo.InvariantCulture)))
            .Append(Part(definition.HasThis ? "1" : "0")).Append(Part(definition.ExplicitThis ? "1" : "0"))
            .Append(Part(returnKey(definition.ReturnType)))
            .Append(Part(definition.Parameters.Count.ToString(CultureInfo.InvariantCulture)));
        foreach (ParameterDefinition parameter in definition.Parameters)
            key.Append(Part(parameterKey(parameter.ParameterType)));
        return key.ToString();
    }

    static string Part(string value) =>
        Encoding.UTF8.GetByteCount(value).ToString(CultureInfo.InvariantCulture) + ":" + value;

    // The `in:` tag keeps an `in` reference distinct from a plain one; plain parameters keep their encoding.
    static string OpenParameter(TypeReference type) =>
        InReferences.Unwrap(type) is { } reference ? "in:" + Part(OpenType(reference)) : OpenType(type);

    // The `readonly:` tag keeps a `ref readonly` return distinct from a plain one.
    static string OpenReturn(TypeReference type) =>
        InReferences.ReadOnlyReturn(type) is { } reference ? "readonly:" + Part(OpenType(reference)) : OpenType(type);

    static string EntryReturn(TypeReference type) =>
        InReferences.ReadOnlyReturn(type) is { } reference ? "readonly:" + Part(EntryType(reference)) : EntryType(type);

    // Entry identities describe specialization inputs; metadata validation still checks supported shapes.
    // Imported signatures keep the stricter encoding below.
    static string EntryParameter(TypeReference type) =>
        InReferences.Unwrap(type) is { } reference ? "in:" + Part(EntryType(reference)) : EntryType(type);

    static string EntryType(TypeReference type)
    {
        RejectModifiers(type);
        return type switch
        {
            GenericInstanceType generic => "generic:" + Part(EntryType(generic.ElementType)) +
                Part(generic.GenericArguments.Count.ToString(CultureInfo.InvariantCulture)) +
                string.Concat(generic.GenericArguments.Select(argument => Part(EntryType(argument)))),
            ByReferenceType reference => "byref:" + Part(EntryType(reference.ElementType)),
            ArrayType { IsVector: true } array => "vector:" + Part(EntryType(array.ElementType)),
            PointerType pointer => "pointer:" + Part(EntryType(pointer.ElementType)),
            FunctionPointerType callable when !callable.HasThis && !callable.ExplicitThis &&
                callable.CallingConvention == MethodCallingConvention.Default =>
                "managed:" + Part(EntryType(callable.ReturnType)) +
                Part(callable.Parameters.Count.ToString(CultureInfo.InvariantCulture)) +
                string.Concat(callable.Parameters.Select(parameter => Part(EntryType(parameter.ParameterType)))),
            FunctionPointerType => throw new InvalidDataException(
                "Unsupported entry function pointer calling convention: " + type.FullName),
            _ => OpenType(type)
        };
    }

    internal static string OpenType(TypeReference type)
    {
        RejectModifiers(type);
        return type switch
        {
            GenericParameter parameter => (parameter.Type == GenericParameterType.Method ? "method:" : "type:") + parameter.Position,
            ByReferenceType reference => "byref:" + Part(OpenType(reference.ElementType)),
            // Spelled as an entry spells a generic instance, so imports match exported definition identities;
            // the closed signature, compared separately, still admits only primitive elements.
            GenericInstanceType span when OpenSpan(span) &&
                (Primitive(span.GenericArguments[0]) || span.GenericArguments[0] is GenericParameter) =>
                "generic:" + Part(OpenType(span.ElementType)) + Part("1") + Part(OpenType(span.GenericArguments[0])),
            TypeSpecification => throw new InvalidDataException("Unsupported imported signature type: " + type.FullName),
            _ => "atom:" + Part(LayoutEvidence.Scope(type)) + Part(type.FullName) + (type.IsValueType ? "v" : "r")
        };
    }
}
