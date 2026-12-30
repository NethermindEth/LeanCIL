using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

/// <summary>Exact external calls a consumer may interpret at a checked import slot.</summary>
internal sealed class ExternalEffects
{
    sealed record EffectCall(string Assembly, string Signature, string? Kind = null);
    sealed record EffectManifest(int Schema, EffectCall[] Calls, string[] OpaqueTypes);
    sealed record Selection(string Assembly, MethodSelector.Parsed Signature);

    /// <summary>A reached call, with the signature read from its MemberRef.</summary>
    internal sealed record Target(string Assembly, string Signature, ContractMethodSignature Metadata)
    {
        internal Descriptor Describe(int slot, string identity, string? contract) =>
            new(slot, identity, Assembly, Signature, contract);
    }

    internal sealed record Descriptor(int Slot, string Identity, string Assembly, string Signature,
        string? ContractConstant);

    static readonly JsonSerializerOptions Json = new(ContractInterface.Json)
    {
        AllowDuplicateProperties = false,
        RespectNullableAnnotations = true,
        RespectRequiredConstructorParameters = true
    };

    readonly Dictionary<(string Type, string Method), List<Selection>> byMember = [];
    readonly string path;
    readonly string sha256;

    ExternalEffects(string path, string sha256)
    {
        this.path = path;
        this.sha256 = sha256;
    }

    /// <summary>Replay uses the recorded input, even when the assembly or extractor has been rebuilt.</summary>
    internal static ExternalEffects? Read(string? path, string output, JsonElement? recorded)
    {
        if (recorded is { } file)
            path = global::Program.ExtractionIdentity.Resolve(output, file.GetProperty("path").GetString()!);
        if (path is null) return null;
        byte[] bytes = File.ReadAllBytes(path);
        string digest = ContractInterface.Hash(bytes);
        if (recorded is { } prior && prior.GetProperty("sha256").GetString() != digest)
            throw new InvalidDataException("External effects manifest digest mismatch: " + path);
        var manifest = JsonSerializer.Deserialize<EffectManifest>(bytes, Json);
        if (manifest is not { Schema: 1, Calls.Length: > 0, OpaqueTypes.Length: 0 })
            throw new InvalidDataException("External effects require schema 1, calls and an empty opaqueTypes list.");
        ExternalEffects effects = new(path, digest);
        foreach (var call in manifest.Calls) effects.Add(call);
        return effects;
    }

    void Add(EffectCall call)
    {
        if (call is null || call.Kind is not (null or "static") || string.IsNullOrWhiteSpace(call.Assembly) ||
            string.IsNullOrWhiteSpace(call.Signature))
            throw new InvalidDataException("External effects require a static call, assembly and signature.");
        var assembly = AssemblyNameReference.Parse(call.Assembly);
        if (assembly.FullName != call.Assembly || string.IsNullOrWhiteSpace(assembly.Name) ||
            assembly.PublicKeyToken is { Length: not (0 or 8) })
            throw new InvalidDataException("External effect requires a full assembly identity: " + call.Assembly);
        var parsed = MethodSelector.Parse(call.Signature);
        if (parsed.Return is null)
            throw new InvalidDataException("External effect requires a full signature including the return type.");
        if (parsed.Type.IndexOfAny(['`', '<', '>', '[', ']', '&', '*']) >= 0 ||
            parsed.Method.IndexOfAny(['`', '<', '>']) >= 0 || parsed.Method is ".ctor" or ".cctor")
            throw new InvalidDataException("External effects require a non-generic static method.");
        bool result = parsed.Return == "System.Void" || ContractMethodMetadata.PrimitiveName(parsed.Return);
        if (!result || !parsed.Parameters.All(ContractMethodMetadata.PrimitiveName))
            throw new InvalidDataException(
                "External effects require integer parameters and an integer or void result.");
        var key = (parsed.Type, parsed.Method);
        if (!byMember.TryGetValue(key, out var calls)) byMember.Add(key, calls = []);
        if (calls.Any(other => other.Assembly == call.Assembly && other.Signature.Return == parsed.Return &&
            other.Signature.Parameters.SequenceEqual(parsed.Parameters)))
            throw new InvalidDataException("Duplicate external effect: " + call.Signature);
        calls.Add(new(call.Assembly, parsed));
    }

    /// <summary>Only a reachable, unmodelled call without a pinned body can reach import admission.</summary>
    internal Target? Select(MethodReference reference, Instruction instruction, bool hasSidecar)
    {
        var owner = reference.DeclaringType;
        if (!byMember.TryGetValue((owner.FullName, reference.Name), out var calls)) return null;
        bool staticMethod = !reference.HasThis && !reference.ExplicitThis &&
            reference is not GenericInstanceMethod && !reference.HasGenericParameters;
        if (!staticMethod || owner.Scope is not AssemblyNameReference assembly ||
            !calls.Any(call => call.Assembly == assembly.FullName && MethodSelector.Matches(reference, call.Signature)))
        {
            // A different overload may have a contract of its own.
            if (hasSidecar) return null;
            throw new InvalidDataException("External effect assembly or signature mismatch: " + reference.FullName);
        }
        if (PinnedAssemblies.Active is not { } pins ||
            AssemblyName.OfScope(owner, pins.IdentityMetadata(owner.Module))?.ToDisplay() != assembly.FullName)
            throw new InvalidDataException("External effect assembly or signature mismatch: " + reference.FullName);
        bool direct = instruction.OpCode.Code == Code.Call &&
            instruction.Previous?.OpCode.OpCodeType != OpCodeType.Prefix;
        bool ordinary = reference.CallingConvention == MethodCallingConvention.Default;
        bool generic = owner is TypeSpecification || owner.HasGenericParameters || reference.ContainsGenericParameter;
        // A MemberRef owner can be a TypeRef without a value-type flag.
        bool primitiveOwner = ContractMethodMetadata.PrimitiveName(owner.FullName) &&
            RuntimeModels.ExactScope(owner, PlatformAssemblies.SystemRuntime);
        bool result = reference.ReturnType.MetadataType == MetadataType.Void ||
            ContractMethodMetadata.Primitive(reference.ReturnType);
        if (!direct || !ordinary || generic || !result || primitiveOwner ||
            reference.Parameters.Any(parameter => !ContractMethodMetadata.Primitive(parameter.ParameterType)))
            throw new InvalidDataException("Unsupported external effect call: " + reference.FullName);
        var signature = new ContractMethodSignature(ContractType.Read(owner), reference.Name, [],
            ContractType.Read(reference.ReturnType),
            [.. reference.Parameters.Select(parameter => ContractType.Read(parameter.ParameterType))],
            [.. reference.Parameters.Select(parameter => (int)parameter.Attributes)]);
        return new(assembly.FullName, reference.FullName, signature);
    }

    internal JsonElement Describe(string output, IEnumerable<Descriptor> bindings) =>
        JsonSerializer.SerializeToElement(new
        {
            path = Path.GetRelativePath(output, path).Replace('\\', '/'),
            sha256, bindings
        }, Json);
}
