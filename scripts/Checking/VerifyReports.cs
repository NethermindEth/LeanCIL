using System.Text.Encodings.Web;
using System.Text.Json;
using System.Text.Json.Nodes;
using System.Text.RegularExpressions;

// The opt-in machine-readable result of `leancil verify --format json`: established facts only, read from
// FailureReports' taxonomy, the failure records `CIL.Observe` logs and the integrity-checked manifest.
internal static partial class VerifyReports
{
    /// <summary>
    /// The version of the report's shape; a change that removes or renames a field, or adds one a reader must check,
    /// increments it.
    /// </summary>
    internal const int Schema = 2;

    /// <summary>The version of the `verify-batch --format json` document's shape, which holds one report per request.
    /// </summary>
    internal const int BatchSchema = 1;

    /// <summary>`CIL.Safety.obligationTags`, the first component of every tag a LeanCIL tactic gives a goal.</summary>
    internal static readonly string[] ObligationTags =
        ["invariant", "measure", "precondition", "wellFormed", "issued", "staticWorld", "raises", "postcondition"];

    static readonly JsonSerializerOptions Json = new()
    {
        WriteIndented = true, Encoder = JavaScriptEncoder.UnsafeRelaxedJsonEscaping
    };

    // Lean's goal display heads each goal of an `unsolved goals` error with `case <tag>` when the goal has a tag.
    [GeneratedRegex(@"^case (?<tag>\S+)$")]
    private static partial Regex GoalCase { get; }

    // A manifest instruction line, `IL_0002: add`.
    [GeneratedRegex(@"\AIL_(?<offset>[0-9a-fA-F]+): (?<text>.*)\z")]
    private static partial Regex ManifestInstruction { get; }

    // One sequence point of `ExtractedSymbols.points`: `(pc, "file", line, column)`.
    [GeneratedRegex("""\((?<pc>\d+), (?<file>"(?:[^"\\]|\\.)*"), (?<line>\d+), (?<column>\d+)\)""")]
    private static partial Regex SymbolPoint { get; }

    /// <summary>A visible sequence point of the PDB: the first pc it covers and its C# location.</summary>
    internal sealed record SourcePoint(int Pc, string File, int Line, int Column)
    {
        internal required bool Ambiguous { get; init; }
    }

    /// <summary>
    /// A method of the manifest: its signature, its instructions by pc, as `IL_0002: add`, and its sequence points
    /// in pc order, null when the extraction has no symbols.
    /// </summary>
    internal sealed record ManifestMethod(string Signature, string[] Instructions, SourcePoint[]? Points = null,
        string? SourceUnavailable = null);

    /// <summary>Why a record carries no C# location when the extraction has no symbols.</summary>
    internal const string NoSymbols = "no checked Symbols.lean is available for this extraction";

    /// <summary>A failure record of `text`, a message `CIL.Observe` logged, or null for any other message.</summary>
    internal static JsonObject? Record(string text)
    {
        if (!text.StartsWith(Program.FailureMarker, StringComparison.Ordinal)) return null;
        try { return JsonNode.Parse(text[Program.FailureMarker.Length..]) as JsonObject; }
        catch (JsonException) { return null; }
    }

    /// <summary>
    /// The open goal of `text`, a message `CIL.Observe` logged under `cil.goals`, or null for any other message:
    /// why it is open, in the report's words, and the goal as Lean prints it.
    /// </summary>
    internal static (string Kind, string Goal)? Goal(string text) => Goal(text, out _);

    // The marker line carries optional structured data. Everything after its newline is display text.
    static (string Kind, string Goal)? Goal(string text, out string? location)
    {
        location = null;
        if (!text.StartsWith(Program.GoalMarker, StringComparison.Ordinal)) return null;
        var parts = text[Program.GoalMarker.Length..].Split('\n', 2);
        var header = parts[0].Split(' ', 2);
        var kind = header[0] switch
        {
            "sorry" => "sorry",
            "error" => "failing tactic",
            "unsolved" => "unsolved",
            _ => null
        };
        if (header.Length == 2)
        {
            if (!header[1].StartsWith('{')) return null;
            location = header[1];
        }
        return kind is null || parts.Length != 2 ? null : (kind, parts[1]);
    }

    sealed record GoalLocation(JsonNode? method, JsonNode? pc, string? instruction, bool invocation);

    // Lean reports natural numbers, which can be larger than a manifest index.
    static int? ObservedIndex(JsonNode? value, string field, JsonObject unknown)
    {
        if (value is null) return null;
        if (value is JsonValue number && number.TryGetValue<int>(out var index) && index >= 0) return index;
        unknown[field] = value.GetValueKind() == JsonValueKind.Number
            ? $"the observed {field} is outside the supported integer range"
            : $"the observed {field} did not reduce to a numeral";
        return null;
    }

    /// <summary>One open goal and the position observed in its elaboration context, when available.</summary>
    static JsonObject OpenGoal(string proof, int line, int column, string message, ManifestMethod[] methods)
    {
        var (kind, text) = Goal(message, out var location)!.Value;
        var record = new JsonObject
        {
            ["file"] = proof, ["line"] = line, ["column"] = column, ["kind"] = kind, ["goal"] = text
        };
        GoalLocation? observed = null;
        if (location is not null)
        {
            // Losing optional metadata, including a Nat outside the manifest index range, never hides a goal.
            try { observed = JsonSerializer.Deserialize<GoalLocation>(location); }
            catch (JsonException) { }
        }
        var unknown = new JsonObject();
        var method = ObservedIndex(observed?.method, "method", unknown);
        var pc = ObservedIndex(observed?.pc, "pc", unknown);
        const string unavailable = "no position on the extracted program was observed for this goal";
        if (method is null)
            unknown["method"] ??= observed is null ? unavailable : "the method index did not reduce to a numeral";
        if (pc is null)
            unknown["pc"] ??= observed is null ? unavailable : observed.invocation
                ? "the goal invokes the method before an instruction has run" : "the pc did not reduce to a numeral";
        else if (observed?.instruction is null)
            unknown["cil.leanInstruction"] = "the instruction lookup did not reduce";
        Position(record, unknown, methods, method, pc, observed?.instruction);
        record["unknown"] = unknown;
        return record;
    }

    /// <summary>Whether `text` is a step of the `CIL.step` trace.</summary>
    internal static bool IsStep(string text) => text.StartsWith(Program.TraceHeader, StringComparison.Ordinal);

    /// <summary>The obligation tags of the goals an `unsolved goals` message lists, checked against the tags.</summary>
    internal static string[] UnsolvedObligations(string message) =>
        message.Split('\n').Select(line => GoalCase.Match(line)).Where(match => match.Success)
            .Select(match => match.Groups["tag"].Value)
            .Where(tag => ObligationTags.Contains(tag.Split('.')[0], StringComparer.Ordinal)).ToArray();

    /// <summary>The manifest's methods, in program order, with the sequence points of Symbols.lean.</summary>
    internal static ManifestMethod[] Methods(string output, Program.DiagnosticSymbols? symbols)
    {
        try
        {
            var identity = JsonNode.Parse(File.ReadAllText(Path.Combine(output, "identity.json")));
            var points = symbols is { Status: "matched", Source: { } source, AmbiguousFiles: { } files }
                ? Points(source, files) : null;
            var unavailable = symbols?.Status switch
            {
                "matched" when symbols.Source is null => "the extraction has no Symbols.lean",
                "matched" => "the portable PDB document paths could not be checked",
                { } status => $"the assembly's portable PDB is {status}",
                null => NoSymbols
            };
            return identity?["methods"]?.AsArray().Select((method, index) =>
            {
                var reference = method?["assembly"]?.GetValue<int>() > 0;
                var locations = reference || points is null ? null : points.ElementAtOrDefault(index) ?? [];
                var reason = reference ? "the extraction reads symbols only for the selected assembly" : unavailable;
                return new ManifestMethod(method?["signature"]?.GetValue<string>() ?? "",
                    method?["instructions"]?.AsArray().Select(line => line?.GetValue<string>() ?? "").ToArray() ?? [],
                    locations, locations is null ? reason : null);
            }).ToArray() ?? [];
        }
        catch (Exception error) when (error is IOException or UnauthorizedAccessException or JsonException
            or InvalidOperationException)
        {
            return [];
        }
    }

    // `ExtractedSymbols.points` of the checked snapshot, one line per method in program order.
    static SourcePoint[][] Points(string source, IReadOnlySet<string> ambiguousFiles)
    {
        static IEnumerable<string> Lines(string source)
        {
            using var reader = new StringReader(source);
            while (reader.ReadLine() is { } line) yield return line;
        }

        SourcePoint ReadPoint(Match point)
        {
            var file = Nethermind.LeanCIL.IdentityText.ReadLiteral(point.Groups["file"].Value);
            return new(int.Parse(point.Groups["pc"].Value), file, int.Parse(point.Groups["line"].Value),
                int.Parse(point.Groups["column"].Value)) { Ambiguous = ambiguousFiles.Contains(file) };
        }

        return Lines(source).SkipWhile(line => !line.StartsWith("def points ", StringComparison.Ordinal))
            .Skip(1).TakeWhile(line => line.StartsWith("  [", StringComparison.Ordinal))
            .Select(line => SymbolPoint.Matches(line).Select(ReadPoint).OrderBy(point => point.Pc).ToArray())
            .ToArray();
    }

    /// <summary>
    /// The failure records of `messages`, the proof's, keyed by the line and column of the error each explains;
    /// a record with no error explains no failure the report lists.
    /// </summary>
    internal static ILookup<(int Line, int Column), JsonObject> Records(
        IEnumerable<(string Severity, int Line, int Column, string Text)> messages) =>
        messages.Select(message => Record(message.Text))
            .Where(record => record?["error"] is JsonObject)
            .ToLookup(record => (record!["error"]!["line"]!.GetValue<int>(),
                record["error"]!["column"]!.GetValue<int>()), record => record!);

    /// <summary>
    /// The report's failures for `diagnostic`: one per record `CIL.Observe` logged for it, or one with the
    /// diagnostic's facts alone when no LeanCIL tactic recorded it.
    /// </summary>
    internal static IEnumerable<JsonObject> Failures(FailureReports.Diagnostic diagnostic, string proof,
        ManifestMethod[] methods, ILookup<(int Line, int Column), JsonObject> records)
    {
        var own = diagnostic is { file: { } file, line: { } line, column: { } column } &&
            Program.LocationComparer.Equals(Path.GetFullPath(file), Path.GetFullPath(proof))
            ? records[(line, column)].ToArray() : [];
        return own.Length == 0 ? [Failure(diagnostic, methods, null)]
            : own.Select(record => Failure(diagnostic, methods, record));
    }

    /// <summary>
    /// One failure: the diagnostic's established facts, the fields `tactic`, its LeanCIL failure record, reported,
    /// and for every field left null the reason it is unknown. Suggestions are kept in their own field.
    /// </summary>
    internal static JsonObject Failure(FailureReports.Diagnostic diagnostic, ManifestMethod[] methods,
        JsonObject? tactic, string? stageReason = null)
    {
        var unknown = new JsonObject();
        var record = new JsonObject
        {
            ["kind"] = diagnostic.kind,
            ["resource"] = diagnostic.resource,
            ["module"] = diagnostic.module,
            ["source"] = diagnostic.file is null ? null : new JsonObject
            {
                ["file"] = diagnostic.file, ["line"] = diagnostic.line, ["column"] = diagnostic.column
            },
            ["message"] = diagnostic.message,
        };
        if (diagnostic.file is null) unknown["source"] = stageReason ?? "Lean reported no location for this error";
        var obligations = new JsonArray();
        if (tactic is null)
        {
            var listed = diagnostic.kind == FailureReports.UnsolvedGoal ? UnsolvedObligations(diagnostic.message) : [];
            foreach (var tag in listed) obligations.Add(tag);
            record["tactic"] = null;
            record["stopped"] = null;
            record["method"] = null;
            record["cil"] = null;
            record["state"] = null;
            record["missing"] = null;
            record["suggestions"] = new JsonArray();
            var untraced = stageReason ?? (diagnostic.kind == FailureReports.UnsolvedGoal
                ? "the proof left these goals open; no LeanCIL tactic stopped on them"
                : "no LeanCIL tactic raised this error: it is Lean's own, or a tactic's outside the LeanCIL framework");
            foreach (var field in new[] { "tactic", "stopped", "method", "cil", "state", "missing" })
                unknown[field] = untraced;
            if (obligations.Count == 0)
                unknown["obligations"] = diagnostic.kind == FailureReports.UnsolvedGoal
                    ? "no unsolved goal carries a LeanCIL obligation tag" : untraced;
        }
        else
        {
            // The record's field names, as this report places them.
            foreach (var (field, reason) in tactic["unknown"]?.AsObject() ?? [])
                unknown[field switch
                {
                    "instruction" => "cil.leanInstruction",
                    "expected" => "state.expected",
                    "reached" => "state.reached",
                    _ => field
                }] = reason?.DeepClone();
            if (tactic["obligation"]?.GetValue<string>() is { } obligation) obligations.Add(obligation);
            else unknown["obligations"] = unknown["obligation"]?.DeepClone() ?? "the goal carries no obligation tag";
            unknown.Remove("obligation");
            record["tactic"] = tactic["tactic"]?.DeepClone();
            record["stopped"] = tactic["stopped"]?.DeepClone();
            var method = ObservedIndex(tactic["method"], "method", unknown);
            var pc = ObservedIndex(tactic["pc"], "pc", unknown);
            Position(record, unknown, methods, method, pc, tactic["instruction"]?.DeepClone());
            var reached = tactic["reached"]?.AsObject();
            var expected = tactic["expected"]?.AsObject();
            record["state"] = reached is { Count: > 0 } || expected is { Count: > 0 }
                ? new JsonObject { ["reached"] = reached?.DeepClone(), ["expected"] = expected?.DeepClone() } : null;
            if (record["state"] is null) unknown["state"] ??= "the tactic reported no state";
            record["missing"] = tactic["missing"] is { } shape
                ? new JsonObject { ["shape"] = shape.DeepClone(), ["residual"] = tactic["residual"]?.DeepClone() }
                : null;
            if (record["missing"] is null) unknown["missing"] ??= "the tactic reported no missing fact";
            record["suggestions"] = tactic["suggestions"]?.DeepClone() ?? new JsonArray();
        }
        record["obligations"] = obligations;
        record["unknown"] = unknown;
        return record;
    }

    /// <summary>Join the observed method and pc to the same manifest and PDB for failures and open goals.</summary>
    static void Position(JsonObject record, JsonObject unknown, ManifestMethod[] methods,
        int? index, int? pc, JsonNode? instruction)
    {
        // A tactic can step a different Lean program with exactly the same method index and pc.
        var unbound = unknown["method.signature"]?.GetValue<string>();
        var known = unbound is null && index is { } i && i >= 0 && i < methods.Length ? methods[i] : null;
        record["method"] = index is null ? null
            : new JsonObject { ["index"] = index, ["signature"] = known?.Signature };
        if (index is not null && known is null && unbound is null)
            unknown["method.signature"] = "the manifest lists no method " + index;
        var line = known is { } method && pc is { } at && at >= 0 && at < method.Instructions.Length
            ? ManifestInstruction.Match(method.Instructions[at]) : null;
        // The C# statement the pc belongs to starts at the last visible sequence point at or before it.
        var point = line is { Success: true } && pc is { } stepped
            ? known?.Points?.LastOrDefault(point => point.Pc <= stepped) : null;
        record["cil"] = pc is null ? null : new JsonObject
        {
            ["pc"] = pc,
            ["ilOffset"] = line is { Success: true } ? Convert.ToInt32(line.Groups["offset"].Value, 16) : null,
            ["instruction"] = line is { Success: true } ? line.Groups["text"].Value : null,
            ["leanInstruction"] = instruction,
            ["source"] = point is null || point.Ambiguous ? null
                : new JsonObject { ["file"] = point.File, ["line"] = point.Line, ["column"] = point.Column },
        };
        if (pc is not null && line is not { Success: true })
        {
            var missing = unbound ?? "the manifest lists no instruction at this method and pc";
            unknown["cil.ilOffset"] = missing;
            unknown["cil.instruction"] = missing;
        }
        if (point is { Ambiguous: true })
            unknown["cil.source"] = "the portable PDB has an ambiguous document path";
        else if (pc is not null && point is null)
            unknown["cil.source"] = known is null || line is not { Success: true }
                ? unbound ?? "no manifest instruction was located for this pc"
                : known.Points is null ? known.SourceUnavailable ?? NoSymbols
                : "the PDB has no visible sequence point at or before this pc in the method";
        if (pc is null)
        {
            unknown["cil"] = unknown["pc"]?.DeepClone() ?? "the tactic reported no pc";
            unknown.Remove("cil.leanInstruction");
        }
        unknown.Remove("pc");
    }

    /// <summary>The report of a run: `verified`, or `failed` with one record per failure, never both.</summary>
    /// <param name="result">`verified` or `failed`.</param>
    /// <param name="failure">The failure behind a `failed` result; null when the run verified.</param>
    /// <param name="theorem">The theorem the run checked.</param>
    /// <param name="proof">The proof file, which every located message and failure names.</param>
    /// <param name="output">The extraction the proof was checked against.</param>
    /// <param name="proofRoot">The proof root the rerun command passes, if the run had one.</param>
    /// <param name="stage">The stage the run reached or failed at.</param>
    /// <param name="axioms">The theorem's axioms, when the proof was checked far enough to read them.</param>
    /// <param name="statement">The theorem's statement, when it was read.</param>
    /// <param name="messages">The proof's informational and warning messages, failure records and trace included.
    /// </param>
    /// <param name="traceRequested">Whether `--trace` asked for each step the proof took.</param>
    /// <param name="proofChecked">Whether Lean checked the proof, so its trace messages exist.</param>
    /// <param name="goalsRequested">Whether `--goals` asked for the goal at each `sorry` and failing tactic.</param>
    /// <param name="specification">The proof module's definitions the statement is stated with, when read.</param>
    /// <param name="binding">Successful certificate binding; failed attempts use failure.binding instead.</param>
    /// <param name="symbols">The selected module's PDB result from this request's extraction check.</param>
    internal static JsonObject Result(string result, FailureReports.Report? failure, string theorem, string proof,
        string output, string? proofRoot, string? stage, string[]? axioms, string? statement,
        IEnumerable<(string Severity, int Line, int Column, string Text)> messages, bool traceRequested = false,
        bool proofChecked = true, bool goalsRequested = false,
        IEnumerable<(string Name, string Text)>? specification = null, Program.BindingSection? binding = null,
        Program.DiagnosticSymbols? symbols = null)
    {
        if (binding is not null && failure?.binding is not null)
            throw new ArgumentException("A report cannot contain successful and failed binding together.");
        var all = messages.ToArray();
        var methods = Methods(output, symbols);
        var records = Records(all);
        var failures = new JsonArray();
        if (failure is not null)
        {
            if (failure.diagnostics.Length > 0)
                foreach (var diagnostic in failure.diagnostics)
                    foreach (var entry in Failures(diagnostic, proof, methods, records)) failures.Add(entry);
            else
            {
                failures.Add(Failure(new(failure.kind, failure.resource, failure.module, failure.file, failure.line,
                    failure.column, failure.message), methods, null,
                    $"the failure is at the {failure.stage} stage, not in a Lean error"));
            }
        }
        var method = failure?.method ?? FailureReports.MethodOf(output);
        JsonObject Located((string Severity, int Line, int Column, string Text) message, bool severity) => new()
        {
            ["file"] = proof, ["line"] = message.Line, ["column"] = message.Column,
            ["severity"] = severity ? message.Severity : null, ["text"] = message.Text
        };
        var unknown = new JsonObject();
        if (!traceRequested || !proofChecked)
            unknown["trace"] = traceRequested ? "the proof was not checked, so no step was traced"
                : "not requested; --trace traces each step the proof takes";
        if (!goalsRequested || !proofChecked)
            unknown["goals"] = goalsRequested ? "the proof was not checked, so no goal was read"
                : "not requested; --goals reports the goal at each sorry and failing tactic";
        if (binding is null && failure?.binding is null) unknown["binding"] = "the run issued no certificate";
        var rerun = failure?.rerun ?? FailureReports.Rerun(theorem, proof, output, proofRoot);
        return new JsonObject
        {
            ["schema"] = Schema,
            ["result"] = result,
            ["stage"] = stage,
            ["theorem"] = theorem,
            ["method"] = method is null ? null : JsonSerializer.SerializeToNode(method),
            ["proof"] = proof,
            ["output"] = output,
            ["axioms"] = axioms is null ? null : new JsonArray([.. axioms.Select(axiom => (JsonNode?)axiom)]),
            ["statement"] = statement,
            // The definitions of the proof module the statement names, as Lean prints their elaborated bodies.
            ["specification"] = specification is null ? null : new JsonArray([.. specification.Select(definition =>
                (JsonNode?)new JsonObject { ["name"] = definition.Name, ["text"] = definition.Text })]),
            // Binding describes the issued certificate or the incomplete attempt's rejected checks.
            ["binding"] = binding is not null ? JsonSerializer.SerializeToNode(binding)
                : failure?.binding is { } failedBinding ? JsonSerializer.SerializeToNode(failedBinding) : null,
            ["failures"] = failures,
            // The proof's own messages; the observer's records are in `failures`, its steps in `trace` and
            // the open goals in `goals`.
            ["messages"] = new JsonArray([.. all.Where(message => Record(message.Text) is null &&
                    !(traceRequested && IsStep(message.Text)) && !(goalsRequested && Goal(message.Text) is not null))
                .Select(message => (JsonNode?)Located(message, true))]),
            // Each goal at a `sorry`, before a failing tactic or left unsolved, as `CIL.Observe` logged it.
            ["goals"] = !goalsRequested || !proofChecked ? null
                : new JsonArray([.. all.Where(message => Goal(message.Text) is not null).Select(message =>
                    (JsonNode?)OpenGoal(proof, message.Line, message.Column, message.Text, methods))]),
            // Each step the proof took, as `CIL.Observe` traced it under `--trace`.
            ["trace"] = !traceRequested || !proofChecked ? null
                : new JsonArray([.. all.Where(message => IsStep(message.Text)).Select(message =>
                {
                    var step = Located(message, false);
                    step.Remove("severity");
                    return (JsonNode?)step;
                })]),
            ["unknown"] = unknown,
            ["rerun"] = new JsonArray([.. rerun
                .Concat(["--format", "json", .. traceRequested ? ["--trace"] : Array.Empty<string>(),
                    .. goalsRequested ? ["--goals"] : Array.Empty<string>()])
                .Select(argument => (JsonNode?)argument)]),
        };
    }

    internal static string Serialize(JsonNode report) => report.ToJsonString(Json) + "\n";
}
