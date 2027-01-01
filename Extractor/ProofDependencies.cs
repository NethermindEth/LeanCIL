using System.Text.Json;
using System.Text.Json.Serialization;
using Nethermind.LeanCIL;

partial class Program
{
    /// <summary>One item of evidence recorded by the verifier, with a caption for text output.</summary>
    sealed record ProofNode(string id, string kind, string evidence, [property: JsonIgnore] string caption,
        object detail);

    /// <summary>A directed relationship between two nodes of the same verification.</summary>
    sealed record ProofEdge(string from, string relation, string to);

    /// <summary>The dependencies of one audited statement, including its inputs and outstanding premises.</summary>
    sealed record ProofGraph(int schema, string root, List<ProofNode> nodes, List<ProofEdge> edges)
    {
        internal string Add(string kind, string evidence, string caption, object detail, string relation,
            string? parent = null, string? id = null)
        {
            id ??= $"{kind}-{nodes.Count}";
            nodes.Add(new(id, kind, evidence, caption, detail));
            edges.Add(new(parent ?? root, relation, id));
            return id;
        }
    }

    /// <summary>
    /// The verified request's own evidence. Another request can own the certificate file at the same output.
    /// A theorem need not say anything about the entry method, even when checked alongside its extraction.
    /// </summary>
    static ProofGraph DependenciesOf(Report report, StatementView? view = null, bool includeInputs = false)
    {
        var statement = StatementOf(report);
        var graph = new ProofGraph(1, "theorem", [], []);
        graph.nodes.Add(new(graph.root, "theorem", "kernel-checked", statement,
            new { name = report.theorem, statement, report.refutation }));
        foreach (var axiom in report.axioms)
            graph.Add("axiom", "assumption", axiom, new { name = axiom }, "depends-on");
        foreach (var reference in report.supportTheorems ?? [])
        {
            var hashes = reference.artifacts.Select(part => $"{part.Key} {part.Value}");
            graph.Add("support-theorem", "kernel-checked",
                $"{reference.theorem} in {reference.module}\n" + string.Join("\n", hashes), reference, "references");
        }
        foreach (var definition in view?.definitions ?? report.specification ?? [])
            graph.Add("definition", "display", definition.text, definition, "displays");
        if (report.statementIdentity is { } audit)
        {
            if (audit.holds is { } holds)
                graph.Add("claim", "audited", holds.contract, holds, "states");
            if (audit.matches is { } matches)
                graph.Add("comparison", "audited", matches ? "requested comparison passed" : "comparison failed",
                    new { matches, audit.mismatch }, "compared-with");
            if (audit.expectedContract is { } pin)
                graph.Add("contract", "input", $"{pin.constant} at {pin.sha256}", pin, "compared-with");
            if (audit.nonVacuity is { } witness)
                graph.Add("witness", "kernel-checked", $"{witness.theorem} ({witness.kind})",
                    witness, "has-witness");
        }

        AddVerificationInputs(graph, report, includeInputs);
        AddContractDependencies(graph, report);
        return graph;
    }

    static void AddVerificationInputs(ProofGraph graph, Report report, bool includeInputs)
    {
        var (entry, assembly, profile) = report.Subject ??
            throw new InvalidDataException("Missing verified extraction for " + report.theorem);
        var extraction = graph.Add("extraction", "checked", $"{entry} in {assembly}",
            new { entry, assembly, report.assemblySha256, report.identitySha256 }, "checked-with");
        graph.Add("profile", "input", profile.GetProperty("Name").GetString()!, profile, "uses", extraction);
        graph.Add("binding", "coverage", string.Join("\n", BindingLines(report.binding)), report.binding,
            "records", extraction);
        var trusted = report.binding.facts.Where(fact => fact.status == BindingStatus.Trusted)
            .Select(fact => JsonSerializer.SerializeToElement(fact.id).GetString()!).ToArray();
        if (trusted.Length != 0)
            graph.Add("trusted-binding", "assumption", string.Join(", ", trusted), new { facts = trusted }, "assumes");
        // A batch can share an output. Use each request's own snapshot even when only the last one is on disk.
        // A consumer may name the proof through a link. The snapshot holds the resolved spelling.
        var proofSha256 = report.inputs.Single(pair => pair.Key.StartsWith("proof:", StringComparison.Ordinal)).Value;
        var inputsSha256 = ContentKey(JsonSerializer.Serialize(report.inputs));
        graph.Add("inputs", "input", $"assembly {report.assemblySha256}\nextraction {report.identitySha256}\n" +
            $"proof {proofSha256}\nframework {report.libraryKey}\nfiles and settings {inputsSha256}", new
            {
                report.assemblySha256, report.identitySha256, report.libraryKey, report.consumerSupportSha256,
                report.batchSourceSha256, proofSha256, inputsSha256, inputs = includeInputs ? report.inputs : null
            }, "recheck-on-change");
        foreach (var type in report.initializedTypes ?? [])
            graph.Add("initialized-type", "assumption", $"{type} initialized", new { type }, "assumes");
        foreach (var field in report.staticValues ?? [])
            graph.Add("static-value", "assumption", field, new { field }, "assumes");
        foreach (var field in report.opaqueStaticValues ?? [])
            graph.Add("opaque-static", "assumption", field, new { field }, "assumes");
        foreach (var assumption in report.initializationAssumptions ?? [])
            graph.Add("initialization", "assumption", assumption.GetRawText(), assumption, "assumes");
        if (report.externalEffects is { } effects)
            graph.Add("external-effects", "assumption", $"{effects.bindings.Length} external effect bindings",
                effects, "assumes");
    }

    static void AddContractDependencies(ProofGraph graph, Report report)
    {
        var composed = report.compositionTheorem is not null && report.compositionAudit is not null;
        if (composed)
            graph.Add("composition", "kernel-checked", report.compositionAudit!.Trim(),
                new { name = report.compositionTheorem, audit = report.compositionAudit },
                "used-in", id: "composition");
        foreach (var assumption in report.assumedContracts ?? [])
            graph.Add("assumed-contract", "assumption", $"{assumption.Identity}: {assumption.Assumption}",
                assumption, "assumes");
        foreach (var contract in report.interfaceContracts ?? [])
            graph.Add("interface", "assumption", contract.identity, contract, "assumes");

        // A dependency listed in a sidecar may be outside the independently replayed closure.
        string Evidence(string? via) => via switch
        {
            AssumedImport => "assumption",
            "independently-verified" when composed => "independently-composed",
            _ => "published"
        };
        var libraries = new Dictionary<string, string>(StringComparer.Ordinal);
        foreach (var library in report.contractDependencies ?? [])
            libraries.Add(library.assemblyIdentity, graph.Add("library", Evidence(library.acceptedVia),
                library.assemblyIdentity, library, "records"));
        foreach (var library in report.contractDependencies ?? [])
            foreach (var dependency in library.dependencies)
                graph.edges.Add(new(libraries[library.assemblyIdentity], "library-depends-on", libraries[dependency]));
        var suppliers = (report.contractDependencies ?? []).ToLookup(library =>
            (library.implementationSha256, library.interfaceDigest));
        foreach (var import in report.imports ?? [])
        {
            var evidence = Evidence(import.acceptedVia);
            var slot = graph.Add("import", evidence, $"slot {import.slot} {import.identity}\n" +
                $"implementation {import.implementationSha256}\ninterface {import.interfaceDigest}\n" +
                import.deploymentObligation, import, "assumes");
            if (evidence == "independently-composed")
                graph.edges.Add(new("composition", "discharges", slot));
            foreach (var library in suppliers[(import.implementationSha256, import.interfaceDigest)])
                graph.edges.Add(new(slot, "supplied-by", libraries[library.assemblyIdentity]));
        }
    }

    static void PrintDependencies(ProofGraph graph, string theorem, string output, int? request = null)
    {
        var label = request is null ? "" : $"request {request} ";
        var path = CliDiagnostics.Printable(CliPaths.Display(output)).Replace("\n", "\\n");
        Console.WriteLine($"Proof dependencies for {label}{path} {theorem}");
        foreach (var node in graph.nodes)
        {
            var text = CliDiagnostics.Printable(node.caption).Replace("\n", "\n    ");
            Console.WriteLine($"  {node.id} [{node.evidence}] {text}");
        }
        foreach (var link in graph.edges)
            Console.WriteLine($"  {link.from} {link.relation} {link.to}");
    }
}
