#:package Mono.Cecil
using System.Text.Json;
using System.Text.Json.Nodes;
using Mono.Cecil;

partial class Program
{
    static readonly string[] ContractDescriptorFields = ["schema", "semanticsVersion", "formatVersion", "frameworkKey",
        "assemblyIdentity", "targetFramework", "interfaceModules", "exports", "dependencies"];

    /// <summary>The interface digest that `export-contracts` writes for <paramref name="contract"/>.</summary>
    /// <remarks>Restates <c>ContractInterface.ComputeInterfaceDigest</c> independently of the extractor.</remarks>
    internal static string ContractInterfaceDigest(JsonObject contract)
    {
        JsonObject descriptor = new();
        foreach (string field in ContractDescriptorFields)
            descriptor[field] = contract[field]!.DeepClone();
        return ContentKey(descriptor.ToJsonString());
    }

    /// <summary>Recomputes the sidecar's interface digest and copies it into every certification object.</summary>
    internal static void BindContractInterface(JsonObject contract)
    {
        contract["interfaceDigest"] = ContractInterfaceDigest(contract);
        foreach (JsonNode? certification in contract["certifications"]!.AsArray())
            if (certification is JsonObject record)
                record["interfaceDigest"] = contract["interfaceDigest"]!.DeepClone();
    }

    /// <summary>The framework key of this checkout's CIL sources and Lean toolchain.</summary>
    static string ContractFrameworkKey()
    {
        IEnumerable<string> sources = Directory.EnumerateFiles(At("CIL"), "*.lean", SearchOption.AllDirectories)
            .Append(At("CIL.lean")).Append(At("lean-toolchain"));
        return ContentKey(string.Join("\n", sources
            .Select(path => (Name: Path.GetRelativePath(Root, path).Replace('\\', '/'), Path: path))
            .OrderBy(item => item.Name, StringComparer.Ordinal).Select(item => item.Name + "=" + Sha(item.Path))));
    }

    /// <summary>
    /// Compiles <paramref name="source"/> as interface module <paramref name="module"/> in <paramref name="probe"/>
    /// and returns the closure digest of <paramref name="constant"/>.
    /// </summary>
    string ContractClosureDigest(string probe, string module, string source, string constant)
    {
        Directory.CreateDirectory(probe);
        string modulePath = Path.Combine(probe, module + ".lean");
        File.WriteAllText(modulePath, source);
        string leanPath = probe + Path.PathSeparator + SessionLeanPath(Library(Inputs(At("CIL.lean"))));
        Run([LeanExecutable, "--root=" + probe, "-o", Path.ChangeExtension(modulePath, ".olean"), modulePath],
            leanPath: leanPath);
        string closureProbe = Path.Combine(probe, "Closure.lean");
        File.WriteAllText(closureProbe,
            "import CIL.Interface.Closure\nimport " + module + "\n#leancil_contract_closure " + constant + "\n");
        string closureLine = Run([LeanExecutable, closureProbe], leanPath: leanPath).Split('\n')
            .Single(line => line.Contains("\"canonical\"", StringComparison.Ordinal));
        return ContentKey(JsonDocument.Parse(closureLine[closureLine.IndexOf('{')..]).RootElement
            .GetProperty("canonical").GetString()!);
    }

    /// <summary>
    /// The `Tests/ContractImports` fixture sidecar, published for the built <paramref name="library"/> with
    /// interface module <paramref name="module"/>.
    /// </summary>
    static JsonObject ImportFixtureContract(string library, string module, string source, string closureDigest)
    {
        JsonObject contract = JsonNode.Parse(File.ReadAllText(At("Tests/ContractImports/Lib.leancil.contracts")))!
            .AsObject();
        using ModuleDefinition definition = ModuleDefinition.ReadModule(new MemoryStream(File.ReadAllBytes(library)));
        string implementationSha256 = Sha(library);
        contract["frameworkKey"] = ContractFrameworkKey();
        contract["assemblyIdentity"] = definition.Assembly.Name.FullName;
        contract["mvid"] = definition.Mvid.ToString();
        contract["implementationSha256"] = implementationSha256;
        contract["interfaceModules"]![0]!["name"] = module;
        contract["interfaceModules"]![0]!["source"] = source;
        foreach (JsonNode record in new[] { contract["exports"]![0]!, contract["certifications"]![0]! })
        {
            record["identity"] = definition.Assembly.Name.FullName +
                "::System.UInt64 ImportFixture.Library::AddOne(System.UInt64)";
            record["closureDigest"] = closureDigest;
        }
        contract["certifications"]![0]!["implementationSha256"] = implementationSha256;
        BindContractInterface(contract);
        return contract;
    }
}
