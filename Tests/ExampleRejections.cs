using System.Text.Json;

partial class Program
{
    sealed record Mutant(string Name, string Assembly, string Refutation);
    sealed record ContractCheck(string Method, string Assembly, string Proof, string Theorem, Mutant[] Mutants);
    sealed record ExampleRequest(string output, string proof, string theorem, string expect, int? refutes);

    /// <summary>Each mutant has to refute the exact statement verified for the original method.</summary>
    static void CheckExampleRefutations(string[] cli, string directory, params ContractCheck[] checks)
    {
        if (Directory.Exists(directory)) DeleteTree(directory);
        var proofRoot = Path.Combine(directory, "Package");
        var sources = Directory.CreateDirectory(Path.Combine(proofRoot, "Client")).FullName;
        var revision = Run(["git", "-C", Root, "rev-parse", "HEAD"]).Trim();
        File.WriteAllText(Path.Combine(proofRoot, "lakefile.toml"),
            "name = \"consumer\"\n[[require]]\nname = \"leancil\"\ngit = " +
            JsonSerializer.Serialize(Root.Replace('\\', '/')) + "\nrev = " + JsonSerializer.Serialize(revision) +
            "\n[[lean_lib]]\nname = \"Client\"\n");
        File.Copy(At("lean-toolchain"), Path.Combine(proofRoot, "lean-toolchain"), overwrite: true);
        Run(["lake", "update"], proofRoot);

        var requests = new List<ExampleRequest>();
        void Add(string assembly, string method, string source, string theorem, int? refutes)
        {
            var output = Path.Combine(directory, $"Extraction{requests.Count}");
            var proof = Path.Combine(sources, $"Proof{requests.Count}.lean");
            File.WriteAllText(proof, source);
            Run([.. cli, "extract", assembly, method, output, "scalar", "--assembly", "Examples"]);
            var expect = refutes is null ? "verified" : "rejected";
            requests.Add(new(output, proof, theorem, expect, refutes));
        }

        foreach (var check in checks)
        {
            var positive = requests.Count;
            Add(check.Assembly, check.Method, File.ReadAllText(check.Proof), check.Theorem, null);
            foreach (var mutant in check.Mutants)
                Add(mutant.Assembly, check.Method, mutant.Refutation, "ExampleProof.refuted", positive);
        }
        var manifest = Path.Combine(directory, "batch.json");
        var results = Path.Combine(directory, "results.json");
        File.WriteAllText(manifest, JsonSerializer.Serialize(new { schema = 1, proofRoot, requests }));
        Run([.. cli, "verify-batch", manifest, "--results", results]);
        var rows = JsonSerializer.Deserialize<JsonElement[]>(File.ReadAllText(results))!;
        if (rows.Length != requests.Count)
            throw new InvalidOperationException("Incomplete batch in " + results);
        foreach (var (request, row) in requests.Zip(rows))
            CheckExampleCertificate(request, row);
        foreach (var check in checks)
            foreach (var mutant in check.Mutants)
                Console.WriteLine($"PASS {mutant.Name} refutes {check.Method} at {check.Theorem}");
    }

    static void CheckExampleCertificate(ExampleRequest request, JsonElement row)
    {
        if (row.GetProperty("theorem").GetString() != request.theorem ||
            row.GetProperty("status").GetString() != request.expect ||
            row.TryGetProperty("error", out var error) && error.ValueKind != JsonValueKind.Null)
            throw new InvalidOperationException("Unexpected result for " + request.output);

        var path = Path.Combine(request.output, "verified.json");
        var certificate = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(path));
        var refuted = certificate.TryGetProperty("refutation", out var witness) &&
            witness.ValueKind == JsonValueKind.Object;
        if (certificate.GetProperty("theorem").GetString() != request.theorem ||
            refuted != request.refutes.HasValue ||
            File.Exists(Path.Combine(request.output, "failed.json")) != refuted)
            throw new InvalidOperationException("Incorrect contract or refutation certificate in " + path);
    }
}
