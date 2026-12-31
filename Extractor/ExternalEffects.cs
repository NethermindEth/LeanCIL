using System.Text.Json;
using System.Text.Json.Serialization;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

/// <summary>Exact external calls a consumer may interpret at a checked import slot.</summary>
internal sealed class ExternalEffects
{
    sealed record EffectCall(string Assembly, string Signature, string? Kind = null);
    sealed record EffectManifest(int Schema, EffectCall[] Calls, string[] OpaqueTypes);
    sealed record Selection(string Assembly, MethodSelector.Parsed Signature, bool Interface);

    /// <summary>A reached call, with the signature read from its MemberRef.</summary>
    internal sealed record Target(string Assembly, string Signature, ContractMethodSignature Metadata,
        bool Interface = false, bool Monitor = false, bool Atomic = false)
    {
        internal Descriptor Describe(int slot, string identity, string? contract) =>
            new(slot, identity, Assembly, Signature, contract, Interface ? "interface" : null);
    }

    internal sealed record Descriptor(int Slot, string Identity, string Assembly, string Signature,
        string? ContractConstant, [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] string? Kind);

    static readonly JsonSerializerOptions Json = new(ContractInterface.Json)
    {
        AllowDuplicateProperties = false,
        RespectNullableAnnotations = true,
        RespectRequiredConstructorParameters = true
    };

    readonly Dictionary<(string Type, string Method), List<Selection>> byMember = [];
    readonly string? path;
    readonly string? sha256;
    readonly string[] interfaceEffects;
    internal bool HasMonitor { get; private set; }
    internal bool HasAtomic { get; private set; }

    ExternalEffects(string? path, string? sha256, InterfaceAssumptions interfaces)
    {
        this.path = path;
        this.sha256 = sha256;
        interfaceEffects = [.. interfaces.Effects];
    }

    /// <summary>Replay uses the recorded input, even when the assembly or extractor has been rebuilt.</summary>
    internal static ExternalEffects? Read(string? path, string output, JsonElement? recorded,
        InterfaceAssumptions interfaces)
    {
        if (recorded is { } file)
        {
            if (file.TryGetProperty("path", out var location))
                path = global::Program.ExtractionIdentity.Resolve(output, location.GetString()!);
            if (file.TryGetProperty("interfaceEffects", out var selectors))
                foreach (var selector in selectors.EnumerateArray())
                    interfaces.Add(InterfaceAssumptions.EffectOption, selector.GetString()!);
        }
        if (path is null)
        {
            if (interfaces.Effects.Count != 0) return new(null, null, interfaces);
            if (recorded is not null) throw new InvalidDataException("Missing recorded external effects.");
            return null;
        }
        byte[] bytes = File.ReadAllBytes(path);
        string digest = ContractInterface.Hash(bytes);
        if (recorded is { } prior && prior.GetProperty("sha256").GetString() != digest)
            throw new InvalidDataException("External effects manifest digest mismatch: " + path);
        var manifest = JsonSerializer.Deserialize<EffectManifest>(bytes, Json);
        if (manifest is not { Schema: 1, Calls.Length: > 0, OpaqueTypes.Length: 0 })
            throw new InvalidDataException("External effects require schema 1, calls and an empty opaqueTypes list.");
        ExternalEffects effects = new(path, digest, interfaces);
        foreach (var call in manifest.Calls) effects.Add(call, interfaces);
        return effects;
    }

    void Add(EffectCall call, InterfaceAssumptions interfaces)
    {
        if (call is null || call.Kind is not (null or "static" or "interface") ||
            string.IsNullOrWhiteSpace(call.Assembly) ||
            string.IsNullOrWhiteSpace(call.Signature))
            throw new InvalidDataException(
                "External effects require a static or interface call, assembly and signature.");
        var assembly = AssemblyNameReference.Parse(call.Assembly);
        if (assembly.FullName != call.Assembly || string.IsNullOrWhiteSpace(assembly.Name) ||
            assembly.PublicKeyToken is { Length: not (0 or 8) })
            throw new InvalidDataException("External effect requires a full assembly identity: " + call.Assembly);
        var parsed = MethodSelector.Parse(call.Signature);
        if (parsed.Return is null)
            throw new InvalidDataException("External effect requires a full signature including the return type.");
        bool instance = call.Kind == "interface";
        if (!instance && MonitorEffects.Selects(call.Assembly, parsed)) HasMonitor = true;
        else if (!instance && AtomicEffects.Selects(call.Assembly, parsed)) HasAtomic = true;
        else ValidateShape(parsed);
        var key = (parsed.Type, parsed.Method);
        if (!byMember.TryGetValue(key, out var calls)) byMember.Add(key, calls = []);
        if (calls.Any(other => other.Assembly == call.Assembly && other.Signature.Return == parsed.Return &&
            other.Signature.Parameters.SequenceEqual(parsed.Parameters)))
            throw new InvalidDataException(
                (instance ? "Duplicate interface effect: " : "Duplicate external effect: ") + call.Signature);
        calls.Add(new(call.Assembly, parsed, instance));
        if (instance) interfaces.AddManifestEffect(call.Assembly, call.Signature, parsed);
    }

    internal static void ValidateShape(MethodSelector.Parsed parsed)
    {
        if (parsed.Type.IndexOfAny(['`', '<', '>', '[', ']', '&', '*']) >= 0 ||
            parsed.Method.IndexOfAny(['`', '<', '>']) >= 0 || parsed.Method is ".ctor" or ".cctor")
            throw new InvalidDataException("External effects require a non-generic method.");
        bool result = parsed.Return is null or "System.Void" || ContractMethodMetadata.PrimitiveName(parsed.Return);
        if (!result || !parsed.Parameters.All(ContractMethodMetadata.PrimitiveName))
            throw new InvalidDataException(
                "External effects require integer parameters and an integer or void result.");
    }

    /// <summary>Only a reachable, unmodelled call without a pinned body can reach import admission.</summary>
    internal Target? Select(MethodReference reference, Instruction instruction, bool hasSidecar)
    {
        var owner = reference.DeclaringType;
        if (!byMember.TryGetValue((owner.FullName, reference.Name), out var calls)) return null;
        bool staticMethod = !reference.HasThis && !reference.ExplicitThis &&
            reference is not GenericInstanceMethod && !reference.HasGenericParameters;
        if (!staticMethod || owner.Scope is not AssemblyNameReference assembly ||
            !calls.Any(call => !call.Interface && call.Assembly == assembly.FullName &&
                MethodSelector.Matches(reference, call.Signature)))
        {
            // A different overload may have a contract of its own.
            if (hasSidecar) return null;
            throw new InvalidDataException("External effect assembly or signature mismatch: " + reference.FullName);
        }
        return CheckedTarget(reference, instruction, instance: false);
    }

    /// <summary>A primitive signature element in the exact runtime reference assembly.</summary>
    internal static bool RuntimeElement(TypeReference type, MetadataType expected) =>
        type.MetadataType == expected && PinnedAssemblies.Active?.Signatures.IsPrimitiveElement(type) == true &&
        RuntimeModels.ExactScope(type, PlatformAssemblies.SystemRuntime);

    internal static Target CheckedTarget(MethodReference reference, Instruction instruction, bool instance)
    {
        var owner = reference.DeclaringType;
        if (owner.Scope is not AssemblyNameReference assembly || PinnedAssemblies.Active is not { } pins ||
            AssemblyName.OfScope(owner, pins.IdentityMetadata(owner.Module))?.ToDisplay() != assembly.FullName)
            throw new InvalidDataException("External effect assembly or signature mismatch: " + reference.FullName);
        bool direct = instruction.OpCode.Code == (instance ? Code.Callvirt : Code.Call) &&
            instruction.Previous?.OpCode.OpCodeType != OpCodeType.Prefix;
        bool ordinary = reference.HasThis == instance && !reference.ExplicitThis &&
            reference.CallingConvention == MethodCallingConvention.Default;
        bool generic = reference is GenericInstanceMethod || reference.HasGenericParameters ||
            owner is TypeSpecification || owner.HasGenericParameters || reference.ContainsGenericParameter;
        bool result = reference.ReturnType.MetadataType == MetadataType.Void ||
            ContractMethodMetadata.Primitive(reference.ReturnType);
        // A MemberRef owner can be a TypeRef without a value-type flag.
        bool primitiveOwner = ContractMethodMetadata.PrimitiveName(owner.FullName) &&
            RuntimeModels.ExactScope(owner, PlatformAssemblies.SystemRuntime);
        bool validOwner = !primitiveOwner && (!instance || !owner.IsValueType);
        bool monitor = !instance && MonitorEffects.Matches(reference);
        bool atomic = !instance && AtomicEffects.Matches(reference);
        bool parameters = monitor || atomic ||
            reference.Parameters.All(parameter => ContractMethodMetadata.Primitive(parameter.ParameterType));
        if (!direct || !ordinary || generic || !result || !validOwner || !parameters)
            throw new InvalidDataException("Unsupported external effect call: " + reference.FullName);
        ContractType Parameter(ParameterDefinition parameter) =>
            monitor && parameter.Index == 0 ? new("object", TypeTests.RuntimeScope, "System.Object") :
                ContractType.Read(parameter.ParameterType);
        var signature = new ContractMethodSignature(ContractType.Read(owner), reference.Name, [],
            ContractType.Read(reference.ReturnType),
            [.. reference.Parameters.Select(Parameter)],
            [.. reference.Parameters.Select(parameter => (int)parameter.Attributes)]);
        return new(assembly.FullName, reference.FullName, signature, instance, monitor, atomic);
    }

    sealed record Evidence(
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] string? Path,
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] string? Sha256,
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] string[]? InterfaceEffects,
        IEnumerable<Descriptor> Bindings);

    internal JsonElement Describe(string output, IEnumerable<Descriptor> bindings) =>
        JsonSerializer.SerializeToElement(new Evidence(
            path is null ? null : Path.GetRelativePath(output, path).Replace('\\', '/'), sha256,
            interfaceEffects.Length == 0 ? null : interfaceEffects, bindings), Json);
}
