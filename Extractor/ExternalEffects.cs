using System.Text.Json;
using System.Text.Json.Serialization;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

/// <summary>Explicit static call identities whose effects an external proof supplies.</summary>
internal sealed class ExternalEffects : IDisposable
{
    internal sealed record Call(string Assembly, string Signature);
    internal sealed record Manifest(int Schema, Call[] Calls, string[] OpaqueTypes);
    [ThreadStatic]
    static ExternalEffects? current;
    readonly ExternalEffects? previous;
    readonly Manifest manifest;
    readonly List<MethodReference> reached = [];
    internal string Path { get; }
    internal string Sha256 { get; }
    internal static ExternalEffects? Active => current;
    internal IReadOnlyList<MethodReference> Reached => reached;

    internal ExternalEffects(string path)
    {
        Path = System.IO.Path.GetFullPath(path);
        byte[] bytes = File.ReadAllBytes(Path);
        Sha256 = Convert.ToHexStringLower(System.Security.Cryptography.SHA256.HashData(bytes));
        manifest = JsonSerializer.Deserialize<Manifest>(bytes, new JsonSerializerOptions {
            PropertyNamingPolicy = JsonNamingPolicy.CamelCase,
            UnmappedMemberHandling = JsonUnmappedMemberHandling.Disallow,
            AllowDuplicateProperties = false, RespectNullableAnnotations = true,
            RespectRequiredConstructorParameters = true
        }) ?? throw new InvalidDataException("Missing external-effects manifest.");
        if (manifest.Schema != 1 || manifest.Calls.Length is 0 or > 100 ||
            manifest.Calls.Any(call => call is null || string.IsNullOrWhiteSpace(call.Assembly) ||
                string.IsNullOrWhiteSpace(call.Signature)) ||
            manifest.Calls.Distinct().Count() != manifest.Calls.Length ||
            manifest.OpaqueTypes.Distinct(StringComparer.Ordinal).Count() != manifest.OpaqueTypes.Length ||
            manifest.OpaqueTypes.Any(type => type != "System.Object"))
            throw new InvalidDataException(
                "External effects require unique scoped calls and supported opaque identities.");
        previous = current;
        current = this;
    }

    internal bool Admits(MethodReference reference)
    {
        if (PinnedAssemblies.Active?.ModuleOf(reference.DeclaringType) is not null ||
            reference is GenericInstanceMethod || reference.HasThis || reference.ExplicitThis ||
            reference.HasGenericParameters || reference.CallingConvention != MethodCallingConvention.Default ||
            reference.DeclaringType is TypeSpecification ||
            reference.DeclaringType.Scope is not AssemblyNameReference scope ||
            !manifest.Calls.Contains(new Call(scope.FullName, reference.FullName)))
            return false;
        if (!reached.Any(method => method.FullName == reference.FullName &&
            method.DeclaringType.Scope is AssemblyNameReference reachedScope &&
            reachedScope.FullName == scope.FullName))
            reached.Add(reference);
        return true;
    }

    /// <summary>An unprefixed static declaration is admission only, never a runtime model.</summary>
    internal static bool IsDeclaredCall(Instruction site) =>
        site.OpCode.Code == Code.Call && site.Previous?.OpCode.OpCodeType != OpCodeType.Prefix &&
        site.Operand is MethodReference reference && Active?.Admits(reference) == true;

    internal bool Opaque(TypeReference type) =>
        type.MetadataType == MetadataType.Object && type is not TypeSpecification &&
        manifest.OpaqueTypes.Contains(type.FullName, StringComparer.Ordinal) &&
        RuntimeModels.ExactScope(type, PlatformAssemblies.SystemRuntime);

    public void Dispose() => current = previous;
}
