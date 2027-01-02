using System.Text.Json;
using System.Text.Json.Nodes;
using System.Text.Json.Serialization;
using Nethermind.LeanCIL;

// Share the same fresh-build and theorem-audit implementation as the test scripts.
partial class Program
{
    sealed record VerificationSettings(int schema, string proof, string theorem, string? proofRoot = null);
    /// <summary>
    /// One request of a batch. A `rejected` request names in `refutes` the index of the request, expecting
    /// verification, whose contract its theorem refutes; `unproved` is the gate runner's own expectation of a proof
    /// that fails at proof checking.
    /// </summary>
    sealed record BatchRequest(string output, string proof, string theorem, string? expect = null,
        int? refutes = null);
    sealed record BatchManifest(int schema, string proofRoot, BatchRequest[] requests);
    sealed record BatchResult(string output, string proof, string theorem, string expect, string status, string stage,
        string? error, string[]? axioms, string? libraryBuild, FailureReports.Report? failure,
        double elapsedSeconds);

    const string BatchManifestError = "Invalid batch manifest: expected schema 1, proofRoot and requests with " +
        "output, proof, theorem, optional expect (verified or rejected), and refutes exactly when a request expects " +
        "rejected.";

    internal const string BatchUsage = "Usage: leancil verify-batch requests.json [--fresh] [--rebuild-library] " +
        "[--parallel count] [--results results.json] [--format text|json] [--trace] [--dependencies] [--check]";

    internal const string VerifyUsage =
        "Usage: leancil verify output-directory [--proof proof.lean] [--theorem name] " +
        "[--fresh] [--rebuild-library] [--proof-root package-directory] [--force-full-verify] " +
        "[--full-artifact Lib=directory]... [--deep-checks digests.sha256] [--format text|json] " +
        "[--trace] [--goals] [--dependencies]";

    /// <summary>
    /// The tool version, the LeanCIL revision and Lean toolchain its framework comes from, and the
    /// Lake requirement a consumer package pins to match it.
    /// </summary>
    internal static string VersionReport()
    {
        var version = InformationalVersion;
        var toolchain = File.ReadAllText(At("lean-toolchain")).Trim();
        var revision = SourceRevision;
        var report = new System.Text.StringBuilder()
            .AppendLine($"leancil {version?.Split('+')[0] ?? "unknown"}")
            .AppendLine($"LeanCIL revision: {revision ?? "unknown (built outside a git checkout)"}")
            .AppendLine($"Lean toolchain: {toolchain}");
        if (revision is not null)
            report.AppendLine("Consumer lakefile.toml requirement:")
                .AppendLine("[[require]]")
                .AppendLine("name = \"leancil\"")
                .AppendLine("git = \"https://github.com/NethermindEth/LeanCIL.git\"")
                .AppendLine($"rev = \"{revision}\"");
        return report.ToString();
    }

    /// <summary>LeanCIL's own example and test modules, which the tool does not ship.</summary>
    static HashSet<string> RepositoryModules() => [.. LeanLibraryPattern.Matches(File.ReadAllText(At("lakefile.toml")))
        .Select(match => match.Groups[1].Value).Where(name => name is not ("CIL" or "StrictBinding")),
        "Examples.Support"];

    // Importing one fails later as a missing Lake source; name the module and its replacement instead.
    static void RequireProofSource(string proof)
    {
        if (!File.Exists(proof))
            throw new FileNotFoundException($"Proof file not found: {CliPaths.Display(proof)}", proof);
        var repository = RepositoryModules();
        var imported = SourceImports(File.ReadAllText(proof)).FirstOrDefault(module => repository.Contains(module) ||
            repository.Any(root => module.StartsWith(root + ".", StringComparison.Ordinal)));
        if (imported is not null)
            throw new InvalidDataException($"{CliPaths.Display(proof)} imports {imported}, a LeanCIL repository " +
                "module that the tool does not ship. Import CIL modules instead; CIL.Safety.Memory.empty replaces " +
                "Examples.empty.");
    }

    /// <summary>How a batch verifies and reports its requests, from the options of `verify-batch`.</summary>
    sealed record BatchOptions(bool Fresh, bool RebuildLibrary, bool Trace, bool CheckOnly, bool Json,
        int? Parallelism, string? ResultsPath, bool Dependencies = false);

    /// <summary>
    /// The outcome of each request in request order, its JSON report under `--format json`, and the report of
    /// each request that verified.
    /// </summary>
    sealed record BatchRun(BatchResult[] Results, JsonArray Reports, Report?[] Verified);

    internal static int VerifyBatch(string[] args)
    {
        if (args.Length == 0 || args[0].StartsWith("--", StringComparison.Ordinal))
            throw new ArgumentException(BatchUsage);
        var manifestPath = Path.GetFullPath(args[0]);
        var options = ParseBatchOptions(args[1..]);
        if (options.CheckOnly && options.Dependencies)
            throw new ArgumentException("--dependencies requires a verified proof. Remove --check.");
        var manifest = JsonSerializer.Deserialize<BatchManifest>(File.ReadAllText(manifestPath),
            new JsonSerializerOptions { UnmappedMemberHandling = JsonUnmappedMemberHandling.Disallow })
            ?? throw new InvalidDataException("Missing batch manifest.");
        if (manifest.requests?.Any(request => request?.expect == "unproved") == true)
            throw new InvalidDataException(BatchManifestError);
        var run = RunBatch(manifest, Path.GetDirectoryName(manifestPath)!, options);
        if (options.Dependencies && !options.Json)
            for (var i = 0; i < run.Verified.Length; i++)
                if (run.Verified[i] is { } verified)
                    PrintDependencies(DependenciesOf(verified), verified.theorem, run.Results[i].output, i);
        var count = run.Results.Length;
        var failed = run.Results.Count(result => result.status == "failed");
        var processInitFailed = run.Results.Count(result =>
            result.status == "failed" && result.failure?.kind == FailureReports.ProcessInitFailed);
        var failedSummary = processInitFailed > 0
            ? $"{failed} failed ({processInitFailed} {FailureReports.ProcessInitFailed})"
            : $"{failed} failed";
        if (options.ResultsPath is not null)
        {
            Directory.CreateDirectory(Path.GetDirectoryName(options.ResultsPath)!);
            File.WriteAllText(options.ResultsPath, JsonSerializer.Serialize(run.Results, Json) + "\n");
        }
        if (options.Json)
            Console.Write(VerifyReports.Serialize(new JsonObject
            {
                ["schema"] = VerifyReports.BatchSchema,
                ["passed"] = count - failed,
                ["failed"] = failed,
                ["requests"] = run.Reports,
            }));
        else Console.WriteLine(options.CheckOnly
            ? $"Compile check: {count - failed} checked, {failedSummary} of {count} requests. " +
                "No verification certificate."
            : $"Batch: {count - failed} passed, {failedSummary} of {count} requests.");
        return failed == 0 ? 0 : 1;
    }

    /// <summary>The options of `verify-batch` after its manifest, each given at most once.</summary>
    static BatchOptions ParseBatchOptions(string[] args)
    {
        var fresh = false;
        var rebuildLibrary = false;
        var trace = false;
        var checkOnly = false;
        var dependencies = false;
        string? format = null;
        int? parallelism = null;
        string? resultsPath = null;
        for (var index = 0; index < args.Length; index++)
        {
            var option = args[index];
            if (option == "--check" && !checkOnly)
            {
                checkOnly = true;
                continue;
            }
            if (option == "--dependencies" && !dependencies)
            {
                dependencies = true;
                continue;
            }
            if (option == "--trace" && !trace)
            {
                trace = true;
                continue;
            }
            if (option == "--rebuild-library" && !rebuildLibrary)
            {
                rebuildLibrary = true;
                continue;
            }
            if (option == "--fresh" && !fresh)
            {
                fresh = true;
                continue;
            }
            if (++index == args.Length || args[index].StartsWith("--", StringComparison.Ordinal))
                throw new ArgumentException($"Missing value for {option}.");
            switch (option)
            {
                case "--parallel" when parallelism is null:
                    parallelism = int.TryParse(args[index], out var degree) && degree > 0 ? degree
                        : throw new ArgumentException("--parallel requires a positive integer.");
                    break;
                case "--results" when resultsPath is null:
                    resultsPath = Path.GetFullPath(args[index]);
                    break;
                case "--format" when format is null:
                    format = args[index] is "text" or "json" ? args[index]
                        : throw new ArgumentException("--format takes text or json.");
                    break;
                default:
                    throw new ArgumentException($"Unknown or duplicate option: {option}");
            }
        }
        return new(fresh, rebuildLibrary, trace, checkOnly, format == "json", parallelism, resultsPath, dependencies);
    }

    /// <summary>
    /// Verifies every request of `manifest`, whose paths are relative to `directory`. A `rejected` request is met
    /// only when its theorem verifies as a refutation of the contract whose `Holds` the request it `refutes`
    /// verified: the kernel accepts it at that statement's counterexample predicate, read in its own extraction.
    /// Requests that expect verification run first, so each refutation is compared with a verified statement; an
    /// `unproved` request, which only gates send, passes when its proof fails at proof checking.
    /// Prints each request's text outcome as soon as it is final, unless the options ask for JSON.
    /// `statements`, parallel to the requests, says what each request's theorem audit reports of its statement.
    /// </summary>
    static BatchRun RunBatch(BatchManifest manifest, string directory, BatchOptions options,
        StatementRequest?[]? statements = null)
    {
        var (fresh, rebuildLibrary, trace, checkOnly, json) =
            (options.Fresh, options.RebuildLibrary, options.Trace, options.CheckOnly, options.Json);
        var parallelism = options.Parallelism;
        if (manifest.schema != 1 || string.IsNullOrWhiteSpace(manifest.proofRoot) || manifest.requests is null || manifest.requests.Length == 0 ||
            manifest.requests.Any(request => request is null || string.IsNullOrWhiteSpace(request.output) ||
                string.IsNullOrWhiteSpace(request.proof) || string.IsNullOrWhiteSpace(request.theorem) ||
                request.expect is not (null or "verified" or "rejected" or "unproved") ||
                (request.refutes is null) == (request.expect == "rejected")))
            throw new InvalidDataException(BatchManifestError);
        var count = manifest.requests.Length;
        for (var i = 0; i < count; i++)
            if (manifest.requests[i].refutes is { } target &&
                (target < 0 || target >= count || manifest.requests[target].expect is not (null or "verified")))
                throw new InvalidDataException($"Request {i} refutes request {target}, which is not a request " +
                    "of this batch that expects verification.");
        if (statements is not null && manifest.requests.Any(request => request.expect == "rejected"))
            throw new ArgumentException("A batch with given statements compares no refutation of its own.");
        var proofRoot = Path.GetFullPath(manifest.proofRoot, directory);
        if (checkOnly && manifest.requests.Any(request => request.expect is "rejected" or "unproved"))
            throw new ArgumentException("--check accepts compilation requests, not rejection expectations.");
        var outcomes = new ConsumerOutcome?[count];
        var assemblies = new string?[count];
        var settings = new string?[count];
        var outputs = manifest.requests.Select(request => Path.GetFullPath(request.output, directory)).ToArray();
        var proofs = manifest.requests.Select(request => Path.GetFullPath(request.proof, directory)).ToArray();
        // Early failures and verified requests share one certificate, including through directory aliases.
        var locations = new string[count];
        for (var i = 0; i < count; i++)
            locations[i] = Directory.Exists(outputs[i]) ? ResolvedPath(outputs[i]) : outputs[i];
        var lastForOutput = Enumerable.Range(0, count).GroupBy(i => locations[i], CollidingLocationComparer)
            .Select(group => group.Max()).ToHashSet();
        for (var i = 0; i < count; i++)
        {
            var request = manifest.requests[i];
            var stage = "proof selection";
            try
            {
                if (!TheoremNamePattern.IsMatch(request.theorem))
                    throw new ArgumentException("Invalid theorem name");
                RequireProofSource(proofs[i]);
                if (!Directory.Exists(outputs[i]))
                {
                    stage = "extraction integrity";
                    throw new DirectoryNotFoundException(
                        $"Extraction directory not found: {CliPaths.Display(outputs[i])}");
                }
                // As in sequential runs, the last request for an output owns its settings.
                if (lastForOutput.Contains(i))
                {
                    File.Delete(Path.Combine(outputs[i], "verified.json"));
                    FailureReports.Delete(outputs[i]);
                    settings[i] = SaveVerificationSettings(outputs[i], proofs[i], request.theorem, proofRoot);
                }
                stage = "extraction integrity";
                var identity = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(outputs[i], "identity.json")));
                assemblies[i] = Path.GetFullPath(identity.GetProperty("assemblyPath").GetString()!, outputs[i]);
            }
            catch (Exception error)
            {
                outcomes[i] = new ConsumerOutcome { Stage = stage, Error = error };
            }
        }
        var refuted = manifest.requests.Where(request => request.refutes is not null)
            .Select(request => request.refutes!.Value).ToHashSet();

        // A refutation that verified but does not refute its target's contract fails at statement identity.
        void JudgeRefutation(int i, ConsumerOutcome outcome)
        {
            if (manifest.requests[i].refutes is not { } target || outcome.Error is not null || outcome.Report is null)
                return;
            var origin = outcomes[target]!;
            var (_, error) = CompareStatement(refutes: true, manifest.requests[i].theorem,
                $"Request {target} ({CliPaths.Display(outputs[target])} {manifest.requests[target].theorem})",
                origin.Stage, origin.Error is null ? origin.Report : null, outcome.Report);
            if (error is null) return;
            (outcome.Stage, outcome.Error) = (StatementIdentityStage, new InvalidOperationException(error));
            if (lastForOutput.Contains(i)) File.Delete(Path.Combine(outputs[i], "verified.json"));
        }

        // Print each request as soon as it is final, so a long batch shows progress; workspaces run in parallel.
        var printed = new bool[count];
        var gate = new object();
        bool Print(int i, ConsumerOutcome outcome)
        {
            var request = manifest.requests[i];
            var expect = checkOnly ? "checked" : request.expect ?? "verified";
            var passed = outcome.Error is null && (checkOnly ? outcome.Checked
                : expect == "unproved" ? outcome.Rejected : outcome.Report is not null);
            lock (gate)
            {
                if (printed[i]) return passed;
                printed[i] = true;
                // The JSON document is printed whole once every request is final.
                if (json) return passed;
                if (passed)
                    Console.WriteLine(checkOnly
                        ? $"PASS Checked {CliPaths.Display(outputs[i])} {request.theorem} " +
                            $"({outcome.ElapsedSeconds:F3}s batch-to-result latency)"
                        : expect == "unproved"
                        ? $"PASS unproved {CliPaths.Display(outputs[i])} {request.theorem} ({outcome.Stage})"
                        : expect == "rejected" && outcome.Report?.refutation is { } refutation
                        ? $"PASS rejected {CliPaths.Display(outputs[i])} {request.theorem} (refutes {
                            refutation.contract} for {refutation.method.signature})"
                        : $"PASS verified {CliPaths.Display(outputs[i])} {request.theorem} " +
                            $"({outcome.ElapsedSeconds:F3}s batch-to-result latency)");
                else
                {
                    var error = outcome.Located() ?? new InvalidOperationException("Verification produced no result.");
                    var kindNote = FailureReports.IsProcessInitFailure(error.Message,
                        error.Data[LeanDiagnostics.HiddenModulesKey] as string[])
                        ? $", kind: {FailureReports.ProcessInitFailed}" : "";
                    Console.WriteLine($"FAIL {CliPaths.Display(outputs[i])} {request.theorem} (stage: {
                        outcome.Stage}{kindNote})" + (expect == "rejected" ? $", no verified refutation of request {
                            request.refutes}" : ""));
                    CliDiagnostics.Write(new CliFailure(outcome.Stage, error), outcome.Stage, true);
                }
                if (trace) Console.Write(TraceReport(Traced(outcome.ProofMessages(proofs[i]), true).Trace, proofs[i]));
                Console.Out.Flush();
            }
            return passed;
        }

        // Each refutation is compared with the statement of the request it refutes, so those run first; both
        // passes share one session and its library.
        using var verification = new Program
        {
            freshProofs = fresh, freshLibrary = rebuildLibrary, structuredFailures = json, tracesSteps = trace
        };
        var selected = Enumerable.Range(0, count).Where(i => outcomes[i] is null).ToArray();
        var (refutations, others) = (selected.Where(i => manifest.requests[i].expect == "rejected").ToArray(),
            selected.Where(i => manifest.requests[i].expect != "rejected").ToArray());
        Verify(others, i => statements?[i] ?? (refuted.Contains(i) ? new(Term: true) : null));
        Verify(refutations, i => outcomes[manifest.requests[i].refutes!.Value] is
            { Error: null, Report: { } origin } && origin.statementIdentity?.term is { } term && StatesContract(term)
                ? new(false, term.GetRawText(), Refuted: true) : null);

        void Verify(int[] indices, Func<int, StatementRequest?> statement)
        {
            if (indices.Length == 0) return;
            var requests = indices.Select(i => new ConsumerRequest(assemblies[i]!, outputs[i], proofs[i],
                manifest.requests[i].theorem, settings[i], manifest.requests[i].expect == "unproved",
                Statement: statement(i))).ToList();
            var verified = verification.VerifyConsumerRequests(proofRoot, requests, null, batch: true,
                parallelism ?? Math.Max(1, Environment.ProcessorCount / 8), (k, outcome) =>
                {
                    JudgeRefutation(indices[k], outcome);
                    Print(indices[k], outcome);
                }, checkOnly: checkOnly);
            for (var k = 0; k < verified.Length; k++)
            {
                JudgeRefutation(indices[k], verified[k]);
                outcomes[indices[k]] = verified[k];
            }
        }
        // A last request rejected before verification leaves no certificate for its output, as in sequential runs.
        foreach (var i in lastForOutput.Where(i => assemblies[i] is null))
            if (Directory.Exists(outputs[i])) File.Delete(Path.Combine(outputs[i], "verified.json"));

        var results = new List<BatchResult>();
        var reports = new JsonArray();
        for (var i = 0; i < count; i++)
        {
            var request = manifest.requests[i];
            var outcome = outcomes[i]!;
            var expect = checkOnly ? "checked" : request.expect ?? "verified";
            var passed = Print(i, outcome);
            var status = passed ? expect : "failed";
            // A verified refutation is a certificate and a failed contract; any other pass leaves no failure.
            var failure = outcome.Located() is { } error
                ? FailureReports.Failed(outcome.Stage, error, request.theorem, proofs[i], outputs[i], proofRoot)
                : outcome.Report is { } report ? FailureReports.Refuted(report.refutation, report.theoremAudit,
                    request.theorem, proofs[i], outputs[i], proofRoot)
                : outcome.Checked ? null
                : FailureReports.Classify(outcome.Stage, outcome.Detail ?? "Verification produced no result.", outcome.Hidden,
                    request.theorem, proofs[i], outputs[i], proofRoot, outcome.Sources);
            if (lastForOutput.Contains(i))
            {
                if (failure is null) FailureReports.Delete(outputs[i]);
                else FailureReports.Write(outputs[i], failure);
            }
            var message = outcome.Error?.Message ?? "Verification produced no result.";
            results.Add(new(outputs[i], proofs[i], request.theorem, expect, status, outcome.Stage,
                passed ? null : expect == "rejected"
                    ? $"No verified refutation of request {request.refutes} (stage: {outcome.Stage}): {message}"
                    : message,
                outcome.Report?.axioms, outcome.Report?.libraryBuild, failure, outcome.ElapsedSeconds));
            if (json) reports.Add(BatchEntry(outcome, failure, expect, status, request.theorem, proofs[i], outputs[i]));
        }
        return new([.. results], reports,
            [.. outcomes.Select(outcome => outcome!.Error is null ? outcome.Report : null)]);

        // A request's expectation and status, with the report `verify --format json` gives for it.
        JsonObject BatchEntry(ConsumerOutcome outcome, FailureReports.Report? failure, string expect, string status,
            string theorem, string proof, string output)
        {
            if (checkOnly)
                return new JsonObject
                {
                    ["expect"] = expect, ["status"] = status, ["output"] = output,
                    ["proof"] = proof, ["theorem"] = theorem, ["stage"] = outcome.Stage,
                    ["elapsedSeconds"] = outcome.ElapsedSeconds,
                    ["failure"] = failure is null ? null : JsonSerializer.SerializeToNode(failure, Json),
                    ["messages"] = JsonSerializer.SerializeToNode(outcome.ProofMessages(proof), Json)
                };
            var messages = outcome.ProofMessages(proof);
            var verified = outcome.Error is null && outcome.Report is not null;
            var report = VerifyReports.Result(verified ? "verified" : "failed", failure, theorem, proof, output,
                proofRoot, verified ? null : outcome.Stage, outcome.Report?.axioms,
                outcome.Report is { } checkedReport ? StatementOf(checkedReport) : null, JsonMessages(messages), trace,
                messages is not null, binding: verified ? outcome.Report!.binding : null, symbols: outcome.Symbols);
            if (verified)
            {
                var graph = DependenciesOf(outcome.Report!, includeInputs: options.Dependencies);
                report["proofGraph"] = JsonSerializer.SerializeToNode(graph, Json);
            }
            return new JsonObject { ["expect"] = expect, ["status"] = status, ["report"] = report };
        }
    }

    /// <summary>The binding facts and inputs recorded by the completed verification.</summary>
    static IEnumerable<string> BindingLines(BindingSection binding)
    {
        static string Name<T>(T value) => JsonSerializer.SerializeToElement(value).GetString()!;
        yield return "Binding: " + Name(binding.mode);
        if (binding.digests is { } digests)
            yield return "Digests: " + CliPaths.Display(digests.path) + " (SHA-256 " + digests.sha256 + ")";
        foreach (var fact in binding.facts)
            yield return Name(fact.id) + ": " + Name(fact.status) +
                (fact.theorem is { } theorem ? " (" + theorem + ")"
                    : fact.reason is { } reason ? " (" + reason + ")" : "");
        foreach (var image in binding.images)
            yield return "Image " + image.identity + ": SHA-256 " + image.sha256 + ", " + Name(image.role) +
                ", " + Name(image.status) + " (" + (image.theorem ?? image.reason) + ")";
        if (binding.sources is { } sources)
        {
            yield return "StrictBinding sources: " + sources.strictBinding;
            yield return "Lean toolchain: " + sources.leanToolchain + " (ran " + sources.lean + ")";
        }
    }

    static VerificationSettings ReadVerificationSettings(string path)
    {
        var saved = JsonSerializer.Deserialize<VerificationSettings>(File.ReadAllText(path),
            new JsonSerializerOptions { UnmappedMemberHandling = JsonUnmappedMemberHandling.Disallow })
            ?? throw new InvalidDataException("Missing verification settings.");
        if (saved.schema != 1 || string.IsNullOrWhiteSpace(saved.proof) || string.IsNullOrWhiteSpace(saved.theorem))
            throw new InvalidDataException("Invalid verification.json: expected schema 1, proof and theorem.");
        return saved;
    }

    // Settings are reusable inputs and survive both successful and failed proofs.
    static string SaveVerificationSettings(string output, string proof, string theorem, string? proofRoot)
    {
        var path = Path.Combine(output, "verification.json");
        var settings = new VerificationSettings(1, Path.GetRelativePath(output, proof).Replace('\\', '/'), theorem,
            proofRoot is null ? null : Path.GetRelativePath(output, proofRoot).Replace('\\', '/'));
        File.WriteAllText(path, JsonSerializer.Serialize(settings, Json) + "\n");
        return path;
    }

    static (JsonElement Manifest, string Assembly, string Identity, string Entry) VerificationInputs(string output)
    {
        var manifest = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "identity.json")));
        var assembly = Path.GetFullPath(manifest.GetProperty("assemblyPath").GetString()!, output);
        return (manifest, assembly, manifest.GetProperty("assemblyIdentity").GetString()!,
            manifest.GetProperty("entry").GetString()!);
    }

    // The certificate records the specification the report shows, read with the statement.
    static void RecordSpecification(string reportPath, Report report, StatementView? view)
    {
        if (view?.definitions is { } specification)
            File.WriteAllText(reportPath,
                JsonSerializer.Serialize(report with { specification = specification }, Json) + "\n");
    }

    static JsonObject VerifiedJson(Report report, StatementView? view, ProofMessage[]? messages, string theorem,
        string proof, string output, string? proofRoot, bool trace, bool goals, DiagnosticSymbols? symbols,
        bool dependencies = false)
    {
        var refutation = FailureReports.Refuted(report.refutation, report.theoremAudit, theorem, proof,
            output, proofRoot);
        if (refutation is not null) FailureReports.Write(output, refutation);
        ProofMessagesReport(Observed(messages, trace, goals).Messages, proof, output);
        var result = VerifyReports.Result("verified", refutation, report.theorem,
            proof, output, proofRoot, null, report.axioms, view?.statement ?? StatementOf(report),
            JsonMessages(messages), trace, messages is not null, goals, Specification(view), report.binding, symbols);
        if (report.assumedContracts is not null)
            result["assumedContracts"] = JsonSerializer.SerializeToNode(report.assumedContracts);
        result["proofGraph"] = JsonSerializer.SerializeToNode(DependenciesOf(report, view, dependencies), Json);
        return result;
    }

    /// <summary>
    /// Checks independent watch outputs against one pinned consumer snapshot. Reports follow request order,
    /// progress follows completion order, and the verifier never refreshes the cycle's extractions.
    /// </summary>
    static JsonNode?[] VerifyWatchBatch(string root, BatchRequest[] requests, string extractor,
        Action<int, bool> progress)
    {
        var reports = new JsonNode?[requests.Length];
        var pending = new List<ConsumerRequest>();
        var indices = new List<int>();
        for (var i = 0; i < requests.Length; i++)
        {
            var (output, proof, theorem, _, _) = requests[i];
            var stage = "proof selection";
            try
            {
                if (Directory.Exists(output))
                {
                    File.Delete(Path.Combine(output, "verified.json"));
                    File.Delete(Path.Combine(output, ProofMessagesText));
                    FailureReports.Delete(output);
                }
                if (!TheoremNamePattern.IsMatch(theorem))
                    throw new ArgumentException("Invalid theorem name");
                RequireProofSource(proof);
                if (!Directory.Exists(output))
                {
                    stage = "extraction integrity";
                    throw new DirectoryNotFoundException($"Extraction directory not found: {CliPaths.Display(output)}");
                }
                var settings = SaveVerificationSettings(output, proof, theorem, root);
                stage = "extraction integrity";
                var (_, assembly, _, _) = VerificationInputs(output);
                pending.Add(new(assembly, output, proof, theorem, settings));
                indices.Add(i);
            }
            catch (Exception error)
            {
                Complete(i, new ConsumerOutcome { Stage = stage, Error = error });
            }
        }
        if (pending.Count == 0) return reports;
        using var verification = new Program
        {
            viewsStatement = true, structuredFailures = true, verificationPolicy = extractor
        };
        var outcomes = verification.VerifyConsumerRequests(root, pending, null, batch: true, parallelism: 1,
            finished: (index, outcome) => Complete(indices[index], outcome));
        // Requests rejected before a workspace starts have no completion callback.
        for (var index = 0; index < outcomes.Length; index++)
            if (reports[indices[index]] is null) Complete(indices[index], outcomes[index]);
        return reports;

        void Complete(int index, ConsumerOutcome outcome)
        {
            var (output, proof, theorem, _, _) = requests[index];
            var reportPath = Path.Combine(output, "verified.json");
            var messages = outcome.ProofMessages(proof);
            var error = outcome.Located();
            if (error is null && outcome.Report is { } report)
            {
                try
                {
                    RecordSpecification(reportPath, report, outcome.Statement);
                    reports[index] = VerifiedJson(report, outcome.Statement, messages, theorem, proof, output,
                        root, trace: false, goals: false, symbols: outcome.Symbols);
                }
                catch (Exception rejected) { error = rejected; }
            }
            if (reports[index] is null)
            {
                if (Directory.Exists(output)) File.Delete(reportPath);
                error ??= new InvalidOperationException("Verification produced no result.");
                var failed = FailureReports.Failed(outcome.Stage, error, theorem, proof, output, root);
                FailureReports.Write(output, failed);
                ProofMessagesReport(Observed(messages, false, false).Messages, proof, output);
                reports[index] = VerifyReports.Result("failed", failed, failed.theorem, failed.proof, output,
                    root, outcome.Stage, null, null, JsonMessages(messages), proofChecked: messages is not null,
                    symbols: outcome.Symbols);
            }
            progress(index, error is null);
        }
    }

    internal static void VerifyArtifacts(string[] args)
    {
        if (args.Length == 0 || args[0].StartsWith("--", StringComparison.Ordinal))
            throw new ArgumentException(VerifyUsage);

        var output = Path.GetFullPath(args[0]);
        // A request for JSON gets JSON for every outcome, including a rejected option after it.
        var json = args.Zip(args.Skip(1)).Any(pair => pair is ("--format", "json"));
        var trace = false;
        var goals = false;
        var dependencies = false;
        string? format = null;
        string? proof = null;
        string? theorem = null;
        var fresh = false;
        var rebuildLibrary = false;
        string? proofRoot = null;
        bool forceFull = false;
        string? digestFile = null;
        DeepCheckRun? deepRun = null;
        Dictionary<string, string> fullArtifacts = new(StringComparer.Ordinal);

        for (var index = 1; index < args.Length; index++)
        {
            var option = args[index];
            if (option == "--force-full-verify" && !forceFull)
            {
                forceFull = true;
                continue;
            }
            if (option == "--rebuild-library" && !rebuildLibrary)
            {
                rebuildLibrary = true;
                continue;
            }
            if (option == "--fresh" && !fresh)
            {
                fresh = true;
                continue;
            }
            if (option == "--trace" && !trace)
            {
                trace = true;
                continue;
            }
            if (option == "--goals" && !goals)
            {
                goals = true;
                continue;
            }
            if (option == "--dependencies" && !dependencies)
            {
                dependencies = true;
                continue;
            }
            if (++index == args.Length || args[index].StartsWith("--", StringComparison.Ordinal))
                throw Rejected(new ArgumentException($"Missing value for {option}."));

            switch (option)
            {
                case "--format" when format is null:
                    format = args[index] is "text" or "json" ? args[index]
                        : throw Rejected(new ArgumentException("--format takes text or json."));
                    break;
                case "--full-artifact":
                    string[] artifact = args[index].Split('=', 2);
                    if (artifact.Length != 2 || string.IsNullOrWhiteSpace(artifact[0]) || string.IsNullOrWhiteSpace(artifact[1]) ||
                        !fullArtifacts.TryAdd(artifact[0], Path.GetFullPath(artifact[1])))
                        throw Rejected(new ArgumentException("--full-artifact requires unique Lib=directory values."));
                    break;
                case "--deep-checks" when digestFile is null:
                    digestFile = args[index];
                    break;
                case "--proof-root" when proofRoot is null:
                    proofRoot = Path.GetFullPath(args[index]);
                    break;
                case "--proof" when proof is null:
                    proof = Path.GetFullPath(args[index]);
                    break;
                case "--theorem" when theorem is null:
                    theorem = args[index];
                    break;
                default:
                    throw Rejected(new ArgumentException($"Unknown or duplicate option: {option}"));
            }
        }

        // A rejected option, reported as JSON when the request asked for it.
        Exception Rejected(ArgumentException error)
        {
            if (!json) return error;
            // The offending option can precede a selection that overrides the saved proof.
            for (var index = 1; index + 1 < args.Length; index++)
            {
                var value = args[index + 1];
                if (string.IsNullOrWhiteSpace(value) || value.StartsWith("--", StringComparison.Ordinal)) continue;
                switch (args[index])
                {
                    case "--proof": proof ??= Path.GetFullPath(value); break;
                    case "--proof-root": proofRoot ??= Path.GetFullPath(value); break;
                    case "--theorem": theorem ??= value; break;
                }
            }
            var failure = FailureReports.Classify("arguments", error.Message, null, theorem, proof, output, proofRoot);
            Console.Write(VerifyReports.Serialize(VerifyReports.Result("failed", failure, failure.theorem,
                failure.proof, output, proofRoot, "arguments", null, null, [],
                traceRequested: args.Contains("--trace"), proofChecked: false,
                goalsRequested: args.Contains("--goals"))));
            return new CliFailure("arguments", error, reported: true);
        }

        var reportPath = Path.Combine(output, "verified.json");
        var settingsPath = Path.Combine(output, "verification.json");
        var stage = "proof selection";
        Program? verification = null;
        JsonObject? revision = null;
        // Set once the verified result is printed, after every check that can still withdraw it.
        var reported = false;
        int OpenGoalCount() => goals ? Observed(verification?.ProofMessages, trace, goals).Goals.Length : 0;
        Exception OpenGoals(int count) => new InvalidOperationException(
            $"{count} goal{(count == 1 ? " remains" : "s remain")} in {CliPaths.Display(proof!)}.");
        // With --goals, a proof that leaves goals ends the run there: neither replay nor audit can accept it.
        void RequireNoOpenGoals()
        {
            if (OpenGoalCount() is not (> 0 and var count)) return;
            stage = OpenGoalsStage;
            throw OpenGoals(count);
        }
        try
        {
            if (File.Exists(settingsPath))
            {
                var saved = ReadVerificationSettings(settingsPath);
                proof ??= Path.GetFullPath(saved.proof, output);
                theorem ??= saved.theorem;
                if (saved.proofRoot is not null) proofRoot ??= Path.GetFullPath(saved.proofRoot, output);
            }

            var hasOutput = Directory.Exists(output);
            if (hasOutput)
            {
                File.Delete(reportPath);
                File.Delete(Path.Combine(output, ProofMessagesText));
            }
            if (fullArtifacts.Count > 0 && !forceFull)
                throw new ArgumentException("--full-artifact requires --force-full-verify.");
            FailureReports.Delete(output);
            theorem ??= "ExampleProof.correctness";
            if (!TheoremNamePattern.IsMatch(theorem))
                throw new ArgumentException("Invalid theorem name");
            // Leave the proof implicit for a missing extraction so a rerun reports the same failure.
            if (hasOutput) proof ??= Path.Combine(output, "Proof.lean");
            if (proof is not null) RequireProofSource(proof);
            if (!hasOutput || proof is null)
            {
                stage = "extraction integrity";
                throw new DirectoryNotFoundException($"Extraction directory not found: {CliPaths.Display(output)}");
            }

            SaveVerificationSettings(output, proof, theorem, proofRoot);
            stage = "extraction integrity";
            if (ExtractAgainIfRebuilt(output) is { } reason)
                (json ? Console.Error : Console.Out).WriteLine("Re-extracted " + CliPaths.Display(output) + ": " +
                    reason + " since extraction.");
            var (manifest, assembly, identity, entry) = VerificationInputs(output);

            if (digestFile is not null)
            {
                stage = "arguments";
                deepRun = new(DeepCheckInputs.Read(digestFile));
                stage = "extraction integrity";
            }

            verification = new()
            {
                freshProofs = fresh || forceFull,
                freshLibrary = rebuildLibrary,
                forceFullVerification = forceFull,
                importClosureFirst = proofRoot is null,
                viewsStatement = true,
                structuredFailures = json,
                observeInputs = goals && json
                    ? (inputs, path) => revision = InspectionRevision(manifest, inputs, path, proofRoot)
                    : null,
                tracesSteps = trace,
                showsGoals = goals
            };
            // Check open goals before replacing the stage that produced them.
            void Advance(string next)
            {
                RequireNoOpenGoals();
                stage = next;
            }
            if (forceFull) verification.fullImportAudit = (artifact, session, module, leanPath) =>
                verification.VerifyFullImports(artifact, session, module, theorem, leanPath, fullArtifacts);
            if (forceFull) verification.PreflightFullImports(output, fullArtifacts);
            var report = proofRoot is null
                ? verification.Verify(assembly, identity, entry, proof, output,
                    theorem: theorem, existingArtifacts: true, settings: settingsPath, stage: Advance,
                    deepChecks: deepRun?.Inputs, deepRun: deepRun)
                : verification.VerifyConsumer(assembly, proof, output, theorem, proofRoot, settingsPath, Advance,
                    deepChecks: deepRun?.Inputs, deepRun: deepRun);
            RequireNoOpenGoals();

            var view = verification.VerifiedStatement;
            RecordSpecification(reportPath, report, view);
            if (json)
            {
                var result = VerifiedJson(report, view, verification.ProofMessages, theorem, proof, output,
                    proofRoot, trace, goals, verification.proofSymbols, dependencies);
                if (revision is not null)
                    ProofInspection.AttachRevision(result, revision);
                Console.Write(VerifyReports.Serialize(result));
                reported = true;
                return;
            }
            Console.WriteLine(report.assumedContracts is null
                ? $"Verified: {report.theorem}" : $"Verified assuming unproved contracts: {report.theorem}");
            foreach (AssumedContract assumed in report.assumedContracts ?? [])
                Console.WriteLine($"  Assumed without proof: {assumed.Identity} in {assumed.AssemblyIdentity}: " +
                    assumed.Assumption);
            Console.WriteLine($"  Assembly: {identity}");
            foreach (var line in SubjectLines(view))
                Console.WriteLine("  " + line);
            Console.WriteLine($"  Extraction entry: {entry}");
            if (manifest.TryGetProperty("initializedTypes", out var initializedTypes))
                foreach (var name in initializedTypes.EnumerateArray())
                    Console.WriteLine($"  Caller assumption: {name.GetString()} initialization completed successfully before invocation.");
            if (manifest.TryGetProperty("staticValues", out var staticValues))
                foreach (var name in staticValues.EnumerateArray())
                    Console.WriteLine($"  Caller assumption: {name.GetString()} keeps the value its static constructor stored.");
            if (manifest.TryGetProperty("opaqueStaticValues", out var opaqueValues))
                foreach (var name in opaqueValues.EnumerateArray())
                    Console.WriteLine($"  Unknown static value: {name.GetString()} is not computed; " +
                        "loads read the caller's static binding.");
            foreach (string assumption in ContractImportAssumptions(manifest))
                Console.WriteLine(report.compositionTheorem is null
                    ? "  Conditional verification: assumes " + assumption + "; implementation contracts are not discharged by hashes or certification records."
                    : "  Original caller premise: " + assumption + "; discharged in " + report.compositionTheorem + ".");
            foreach (PublishedImport import in report.imports ?? [])
            {
                Console.WriteLine("  Imported contract accepted via " + import.acceptedVia + ": " + import.identity);
                Console.WriteLine(import.assumption is { } assumption
                    ? "  Stated assumption (unauthenticated sidecar record, sidecar SHA-256 " + import.sidecarSha256 +
                        "; no proof): " + assumption
                    : "  Published certification (unauthenticated sidecar record, sidecar SHA-256 " + import.sidecarSha256 +
                        "): " + import.certificationTheorem + " : " + import.certificationStatement);
                Console.WriteLine("  Deployment obligation: " + import.deploymentObligation);
            }
            foreach (AssumedInterfaceContract contract in report.interfaceContracts ?? [])
                Console.WriteLine("  Assumed interface contract: every implementation of " + contract.identity +
                    " satisfies " + contract.contractConstant + ". " + contract.deploymentObligation);
            if (report.externalEffects is { } effects)
            {
                if (effects.sha256 is { } digest)
                    Console.WriteLine("  External effects manifest SHA-256: " + digest);
                foreach (var binding in effects.bindings)
                    Console.WriteLine($"  External effect at slot {binding.GetProperty("slot")}: " +
                        binding.GetProperty("identity").GetString());
            }
            if (report.compositionTheorem is not null)
                Console.WriteLine("  Independently composed theorem: " + report.compositionTheorem);
            Console.WriteLine($"  Proof: {CliPaths.Display(proof)}");
            Console.WriteLine($"  Axioms: {(report.axioms.Length == 0 ? "none" : string.Join(", ", report.axioms))}");
            foreach (var line in BindingLines(report.binding)) Console.WriteLine("  " + line);
            var refuted = FailureReports.Refuted(report.refutation, report.theoremAudit, theorem, proof, output,
                proofRoot);
            if (refuted is not null)
            {
                FailureReports.Write(output, refuted);
                Console.WriteLine($"  Refutes: the contract (theorem at {CliPaths.Display(proof)}:{refuted.line}:{refuted.column})");
                Console.WriteLine($"  Failure: {CliPaths.Display(Path.Combine(output, FailureReports.FileName))}");
            }
            Console.WriteLine($"  Settings: {CliPaths.Display(settingsPath)}");
            Console.WriteLine($"  Report: {CliPaths.Display(reportPath)}");
            Console.WriteLine("  Statement:");
            var statement = view?.statement ?? StatementOf(report);
            foreach (var line in statement.Split('\n'))
                Console.WriteLine("    " + line.TrimEnd());
            Console.Write(SpecificationReport(view));
            if (dependencies) PrintDependencies(DependenciesOf(report, view), report.theorem, output);
            var (proofMessages, steps, _) = Observed(verification.ProofMessages, trace, goals);
            Console.Write(ProofMessagesReport(proofMessages, proof, output));
            Console.Write(TraceReport(steps, proof));
            reported = true;
        }
        catch (Exception error)
        {
            if (Directory.Exists(output)) File.Delete(reportPath);
            // A package's goals are read after its replay and audit, which a `sorry` fails first; a Lean
            // error keeps its own stage and report.
            if (stage is not ("proof checking" or OpenGoalsStage) && OpenGoalCount() is > 0 and var open)
                (stage, error) = (OpenGoalsStage, OpenGoals(open));
            var failed = FailureReports.Failed(stage, error, theorem, proof, output, proofRoot);
            failed = failed with { binding = deepRun?.Attempt?.Failure(stage, error.Message) };
            FailureReports.Write(output, failed);
            var (proofMessages, steps, openGoals) = Observed(verification?.ProofMessages, trace, goals);
            // With --goals the terminal shows the goals alone; the proof's messages stay in their file.
            var messages = proof is null ? ""
                : (goals && verification?.ProofMessages is not null ? GoalsReport(openGoals, proof) : "") +
                    ProofMessagesReport(proofMessages, proof, output, listed: !goals) + TraceReport(steps, proof);
            if (json)
            {
                var result = VerifyReports.Result("failed", failed, failed.theorem,
                    failed.proof, output, proofRoot, stage, null, null, JsonMessages(verification?.ProofMessages),
                    trace, verification?.ProofMessages is not null, goals, symbols: verification?.proofSymbols);
                if (revision is not null)
                    ProofInspection.AttachRevision(result, revision);
                Console.Write(VerifyReports.Serialize(result));
                throw new CliFailure(stage, error, reported: true);
            }
            var failure = new CliFailure(stage, error);
            if (messages.Length > 0) failure.Data[CliDiagnostics.ProofMessagesKey] = messages;
            // A proof Lean or the audit refused is where an author next wants the goals.
            if (!goals && stage is "proof checking" or "theorem audit" &&
                failed.kind != FailureReports.ProcessInitFailed)
                failure.Data[CliDiagnostics.HintKey] = "Goals: add --goals to print the goal at each `sorry` and " +
                    "failing tactic.";
            throw failure;
        }
        finally
        {
            ((IDisposable?)verification)?.Dispose();
            // The certificate is written and stays; a whole library that fails to build still fails the command.
            if (reported)
            {
                try { verification!.CompleteLibrary(); }
                catch (InvalidOperationException error) { throw new CliFailure("Lean library build", error); }
            }
        }
    }

    /// <summary>
    /// Extracts `output` again from its recorded settings when its assembly or the extractor changed since
    /// extraction, and says which; null when both are unchanged. A changed artifact with unchanged inputs is
    /// left for the integrity check to reject.
    /// </summary>
    internal static string? ExtractAgainIfRebuilt(string output)
    {
        var identity = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "identity.json")));
        var assembly = Path.GetFullPath(identity.GetProperty("assemblyPath").GetString()!, output);
        string? reason = !File.Exists(assembly) ? null
            : Sha(assembly) != identity.GetProperty("assemblySha256").GetString() ? "the assembly changed"
            : Sha(ExtractorPath) != identity.GetProperty("extractorSha256").GetString() ? "the extractor changed"
            : null;
        if (reason is not null) Nethermind.LeanCIL.Program.ExtractRecorded(output);
        return reason;
    }

    static IEnumerable<(string, int, int, string)> JsonMessages(ProofMessage[]? messages) =>
        (messages ?? []).Select(message => (message.severity, message.line, message.column, message.text));

    /// <summary>The verified statement as the theorem audit printed it.</summary>
    static string StatementOf(Report report)
    {
        // AuditText puts the axiom summary last. A string in the statement can quote the theorem name too.
        var audit = report.theoremAudit.AsSpan().TrimEnd();
        var summary = audit.LastIndexOf('\n');
        return summary < 0 ? "" : audit[..summary].Trim().ToString();
    }

    /// <summary>Record diagnostic inputs before elaboration, independently of any certificate.</summary>
    static JsonObject InspectionRevision(JsonElement manifest, SortedDictionary<string, string> inputs,
        string proof, string? root)
    {
        var dependencies = new JsonObject
        {
            ["librarySourcesSha256"] = ContentKey(JsonSerializer.Serialize(LibrarySources(inputs)))
        };
        foreach (var field in new[] { "references", "imports", "importGraph", "interfaceContracts", "importModules",
            "interfaceAssumptions", "initializationAssumptions", "staticValues", "opaqueStaticValues",
            "initializedTypes", "staticIdentities", "assumedContractsFile" })
            if (manifest.TryGetProperty(field, out var value))
                dependencies[field] = JsonSerializer.SerializeToNode(value);
        if (EffectReport(manifest) is { } effects)
            dependencies["externalEffects"] = JsonSerializer.SerializeToNode(effects);
        var sources = new SortedDictionary<string, string>(StringComparer.Ordinal);
        if (root is not null)
        {
            foreach (var (name, hash) in inputs)
            {
                if (name.StartsWith("consumer:", StringComparison.Ordinal) && name != "consumer:" + proof)
                    sources[Path.GetRelativePath(root, name[9..]).Replace('\\', '/')] = hash;
                else if (name.StartsWith("revision:", StringComparison.Ordinal))
                    sources[name] = hash;
            }
        }
        dependencies["packageSources"] = JsonSerializer.SerializeToNode(sources);
        return new JsonObject
        {
            ["proofSha256"] = inputs["proof:" + proof],
            ["extractionSha256"] = manifest.GetProperty("generatedSha256").GetString(),
            ["extractorSha256"] = manifest.GetProperty("extractorSha256").GetString(),
            ["profile"] = JsonSerializer.SerializeToNode(manifest.GetProperty("profile")),
            ["dependencies"] = dependencies
        };
    }

    /// <summary>
    /// The proof's messages without the step trace, and the trace when the run asked for it; a trace message
    /// in a run that did not ask for one is the proof's own, and stays with its messages.
    /// </summary>
    static (ProofMessage[]? Messages, ProofMessage[]? Trace) Traced(ProofMessage[]? messages, bool trace)
    {
        var (own, steps, _) = Observed(messages, trace, goals: false);
        return (own, steps);
    }

    /// <summary>The stage of a `--goals` run that ended at the goals its proof check left.</summary>
    const string OpenGoalsStage = "open goals";

    /// <summary>
    /// The proof's messages apart from what the observer logged for the run: the step trace under `--trace`
    /// and the open goals under `--goals`. Observer text a run did not ask for is the proof's own message.
    /// </summary>
    static (ProofMessage[]? Messages, ProofMessage[]? Trace, ProofMessage[] Goals) Observed(
        ProofMessage[]? messages, bool trace, bool goals)
    {
        if (messages is null) return (null, null, []);
        bool Step(ProofMessage message) => trace && VerifyReports.IsStep(message.text);
        bool Goal(ProofMessage message) => goals && VerifyReports.Goal(message.text) is not null;
        return ([.. messages.Where(message => !Step(message) && !Goal(message))],
            trace ? [.. messages.Where(Step)] : null, [.. messages.Where(Goal)]);
    }

    /// <summary>
    /// Each open goal at its place in the proof, in source order: the goal at a `sorry`, before a tactic that
    /// raised an error, or left unsolved by a tactic block.
    /// </summary>
    static string GoalsReport(ProofMessage[] goals, string proof)
    {
        if (goals.Length == 0) return "  Goals: none; no `sorry` or failing tactic was reached\n";
        var report = new System.Text.StringBuilder($"  Goals ({goals.Length}):\n");
        foreach (var message in goals)
        {
            var (kind, goal) = VerifyReports.Goal(message.text)!.Value;
            foreach (var line in GoalLines($"{CliPaths.Display(proof)}:{message.line}:{message.column}", kind, goal))
                report.Append(line).Append('\n');
        }
        return report.ToString();
    }

    /// <summary>The report lines of one open goal: its place and kind, then the goal as Lean prints it.</summary>
    static IEnumerable<string> GoalLines(string place, string kind, string goal) =>
        CliDiagnostics.Printable(goal).Split('\n').Select(line => ("      " + line).TrimEnd())
            .Prepend($"    {place}: {kind}");

    static IEnumerable<(string Name, string Text)>? Specification(StatementView? view) =>
        view?.definitions?.Select(definition => (definition.name, definition.text));

    /// <summary>
    /// The proof module's definitions the statement is stated with, such as its precondition and
    /// postcondition, as Lean prints their elaborated bodies; nothing when it uses none.
    /// </summary>
    static string SpecificationReport(StatementView? view)
    {
        if (view?.definitions is not { Length: > 0 } definitions) return "";
        var report = new System.Text.StringBuilder("  Specification:\n");
        foreach (var definition in definitions)
            foreach (var line in CliDiagnostics.Printable(definition.text).Split('\n'))
                report.Append(("    " + line).TrimEnd()).Append('\n');
        return report.ToString();
    }

    /// <summary>
    /// The step trace in full, each step and each tactic's summary at its location in the proof, or nothing
    /// without `--trace`.
    /// </summary>
    static string TraceReport(ProofMessage[]? steps, string proof)
    {
        if (steps is null) return "";
        var report = new System.Text.StringBuilder($"  Trace ({steps.Length} entries):\n");
        foreach (var step in steps)
        {
            var located = $"{CliPaths.Display(proof)}:{step.line}:{step.column}: {CliDiagnostics.Printable(step.text)}";
            foreach (var line in located.Split('\n'))
                report.Append(("    " + line).TrimEnd()).Append('\n');
        }
        return report.ToString();
    }

    const string ProofMessagesText = "proof-messages.txt";
    const int ProofMessageLines = 60;

    /// <summary>
    /// The proof's informational and warning messages located in its source, bounded for the terminal;
    /// the full text is written to proof-messages.txt in the output directory. Unless `listed`, the report
    /// only counts them and names that file.
    /// </summary>
    static string ProofMessagesReport(ProofMessage[]? messages, string proof, string output, bool listed = true)
    {
        if (messages is not { Length: > 0 }) return "";
        var full = string.Concat(messages.Select(message =>
            $"{CliPaths.Display(proof)}:{message.line}:{message.column}: {message.severity}: " +
            $"{CliDiagnostics.Printable(message.text)}\n"));
        var path = Path.Combine(output, ProofMessagesText);
        File.WriteAllText(path, full);
        if (!listed) return $"  Lean messages ({messages.Length}): {CliPaths.Display(path)}\n";
        var lines = full.TrimEnd('\n').Split('\n');
        var report = new System.Text.StringBuilder($"  Lean messages ({messages.Length}):\n");
        foreach (var line in lines.Take(ProofMessageLines))
            report.Append(("    " + line).TrimEnd()).Append('\n');
        if (lines.Length > ProofMessageLines)
            report.Append($"    ... {lines.Length - ProofMessageLines} more lines in {CliPaths.Display(path)}\n");
        return report.ToString();
    }

    /// <summary>
    /// Report lines naming each method the statement names through a framework predicate: `Subject` in
    /// its conclusion, `Premise` in a hypothesis. Nothing is claimed for a method the statement leaves open.
    /// </summary>
    static IEnumerable<string> SubjectLines(StatementView? view)
    {
        if (view is null)
        {
            yield return "Subject: not identified; read the statement below";
            yield break;
        }
        var subjects = view.subjects
            .DistinctBy(subject => (subject.role, subject.head, subject.extracted, subject.method)).ToArray();
        foreach (var subject in subjects)
        {
            var label = subject.role == "premise" ? "Premise" : "Subject";
            var method = subject switch
            {
                { extracted: false } => "a method of a program other than Extracted.program",
                { method: null } => "a method index the statement does not fix",
                { signature: { } signature } => $"{signature} (method {subject.method})",
                _ => $"method {subject.method}, which Extracted.program does not contain"
            };
            yield return $"{label}: {method} via {subject.head}";
        }
        if (!subjects.Any(subject => subject.role != "premise"))
            yield return "Subject: none identified; the conclusion names no method through a framework predicate";
    }
}
