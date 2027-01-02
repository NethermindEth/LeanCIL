using System.Buffers;
using System.Security.Cryptography;
using System.Text.Json;
using System.Text.Json.Nodes;

namespace Nethermind.LeanCIL;

/// <summary>Read one saved verification report without executing or loading its proof package.</summary>
internal static class ProofInspection
{
    internal const string Usage = "Usage: leancil obligations report.json [--compare earlier.json] " +
        "[--mcp | [--id id] [--format json]]";

    internal static int Run(string[] args)
    {
        var server = args is [_, .., "--mcp"];
        if (server) args = args[..^1];
        if (args.Length % 2 != 1) throw new ArgumentException(Usage);
        string? selected = null, earlier = null;
        bool format = false;
        for (int i = 1; i < args.Length; i += 2)
            switch (args[i])
            {
                case "--id" when !server && selected is null: selected = args[i + 1]; break;
                case "--compare" when earlier is null: earlier = args[i + 1]; break;
                case "--format" when !server && !format && args[i + 1] == "json": format = true; break;
                default: throw new ArgumentException(Usage);
            }
        JsonObject Lookup(string? id) => Inspect(Read(args[0]), id, earlier is null ? null : Read(earlier));
        if (server) InspectionServer.Serve(Lookup);
        else Console.Write(VerifyReports.Serialize(Lookup(selected)));
        return 0;
    }

    // Paths inside a report are untrusted display data. Only the arguments select files.
    static JsonObject Read(string path)
    {
        using var input = File.OpenRead(path);
        const int maxReportBytes = 32 * 1024 * 1024;
        if (input.Length > maxReportBytes)
            throw new InvalidDataException("Inspection needs a report of at most 32 MiB.");
        var options = new JsonDocumentOptions { AllowDuplicateProperties = false, MaxDepth = 48 };
        if (JsonNode.Parse(input, documentOptions: options) is not JsonObject report ||
            report["schema"]?.GetValue<int>() != VerifyReports.Schema ||
            report["result"]?.GetValue<string>() is not ("verified" or "failed") ||
            string.IsNullOrEmpty(report["theorem"]?.GetValue<string>()) ||
            report["failures"] is not JsonArray failures || failures.Any(row => row is not JsonObject) ||
            report["goals"] is not (null or JsonArray) || report["revision"] is not JsonObject revision ||
            revision["profile"] is not JsonObject || revision["dependencies"] is not JsonObject ||
            !DigestPresent(revision, "proofSha256") || !DigestPresent(revision, "extractionSha256") ||
            !DigestPresent(revision, "extractorSha256") || report["method"] is not JsonObject method ||
            !DigestPresent(method, "assemblySha256") || string.IsNullOrEmpty(method["entry"]?.GetValue<string>()))
            throw new InvalidDataException("Expected a report from leancil verify --goals --format json.");
        return report;
    }

    static bool DigestPresent(JsonObject source, string name) =>
        source[name]?.GetValue<string>() is { Length: 64 } digest && digest.All(char.IsAsciiHexDigit);

    // A JSON editor may reorder fields without changing a proof input. Array order remains significant.
    static void WriteInput(Utf8JsonWriter writer, JsonNode? input)
    {
        switch (input)
        {
            case JsonObject fields:
                writer.WriteStartObject();
                foreach (var (key, value) in fields.OrderBy(field => field.Key, StringComparer.Ordinal))
                {
                    writer.WritePropertyName(key);
                    WriteInput(writer, value);
                }
                writer.WriteEndObject();
                break;
            case JsonArray items:
                writer.WriteStartArray();
                foreach (var item in items) WriteInput(writer, item);
                writer.WriteEndArray();
                break;
            case null: writer.WriteNullValue(); break;
            default: input.WriteTo(writer); break;
        }
    }

    static string Digest(JsonNode node)
    {
        var buffer = new ArrayBufferWriter<byte>();
        using (var writer = new Utf8JsonWriter(buffer)) WriteInput(writer, node);
        return Convert.ToHexStringLower(SHA256.HashData(buffer.WrittenSpan));
    }

    /// <summary>Keep an unread statement distinct from an established empty specification.</summary>
    static JsonObject Fingerprints(JsonObject report)
    {
        var revision = report["revision"]!;
        var statement = report["statement"];
        return new JsonObject
        {
            ["implementation"] = report["method"]?["assemblySha256"]?.DeepClone(),
            ["extraction"] = revision["extractionSha256"]?.DeepClone(),
            ["extractor"] = revision["extractorSha256"]?.DeepClone(),
            ["profile"] = revision["profile"] is { } profile ? Digest(profile) : null,
            ["proof"] = revision["proofSha256"]?.DeepClone(),
            ["dependencies"] = revision["dependencies"] is { } dependencies ? Digest(dependencies) : null,
            ["specification"] = statement is null ? null
                : Digest(new JsonArray(statement.DeepClone(), report["specification"]?.DeepClone()))
        };
    }

    static (JsonObject? Changes, JsonObject? Comparison) Compare(JsonObject report, JsonObject fingerprints,
        List<Observation>? observed, JsonObject? earlier)
    {
        if (earlier is null) return default;
        if (!JsonNode.DeepEquals(report["theorem"], earlier["theorem"]) ||
            !JsonNode.DeepEquals(report["method"]?["entry"], earlier["method"]?["entry"]))
            throw new InvalidDataException("The reports must name the same theorem and method.");
        var before = Fingerprints(earlier);
        var changes = new JsonObject();
        foreach (var (field, current) in fingerprints)
            changes[field] = current is null || before[field] is null ? "unknown"
                : JsonNode.DeepEquals(current, before[field]) ? "same" : "changed";
        return (changes, CompareGoals(Observations(earlier, before), observed));
    }

    readonly record struct Location(string File, int Line, int Column);
    readonly record struct Observation(JsonObject Goal, Location At, string Kind, string Text, string Id);

    // Lean counts lines from one and columns from zero. An unusable diagnostic location links to no goal.
    static Location? Position(JsonNode? source) =>
        source is JsonObject fields && fields["file"] is JsonValue path &&
        path.TryGetValue<string>(out var file) && !string.IsNullOrWhiteSpace(file) &&
        fields["line"] is JsonValue row && row.TryGetValue<int>(out var line) && line > 0 &&
        fields["column"] is JsonValue offset && offset.TryGetValue<int>(out var column) && column >= 0
            ? new(file, line, column) : null;

    /// <summary>Identify a goal within one proof and semantic revision, independently of checkout paths.</summary>
    static List<Observation>? Observations(JsonObject report, JsonObject fingerprints)
    {
        if (report["goals"] is not JsonArray goals) return null;
        var scope = Digest(new JsonArray(report["theorem"]?.DeepClone(), report["method"]?["entry"]?.DeepClone(),
            fingerprints.DeepClone()));
        var occurrences = new Dictionary<string, int>(StringComparer.Ordinal);
        var observations = new List<Observation>(goals.Count);
        foreach (var item in goals)
        {
            if (item is not JsonObject goal || Position(goal) is not { } at ||
                goal["goal"]?.GetValue<string>() is not { } text || goal["kind"]?.GetValue<string>() is not { } kind)
                throw new InvalidDataException("An open goal requires its proof position, kind and goal.");
            text = text.ReplaceLineEndings("\n");
            var key = Digest(new JsonArray(scope, at.Line, at.Column, kind, text,
                goal["method"]?["index"]?.DeepClone(), goal["cil"]?["pc"]?.DeepClone()));
            var ordinal = occurrences.GetValueOrDefault(key);
            occurrences[key] = ordinal + 1;
            var id = Digest(new JsonArray(key, ordinal));
            observations.Add(new(goal, at, kind, text, id));
        }
        return observations;
    }

    // Across revisions, require the full recorded locations, including optional CIL and source details.
    static string MatchKey(Observation item) => Digest(new JsonArray(item.At.File, item.At.Line, item.At.Column,
        item.Kind, item.Text, item.Goal["method"]?.DeepClone(), item.Goal["cil"]?.DeepClone()));

    /// <summary>Pair equal observations in report order. Missing observations tell us nothing about a goal.</summary>
    static JsonObject CompareGoals(List<Observation>? earlier, List<Observation>? current)
    {
        var comparison = new JsonObject
        {
            ["earlierObserved"] = earlier is not null, ["currentObserved"] = current is not null,
            ["matched"] = null, ["earlierOnly"] = null, ["currentOnly"] = null
        };
        if (earlier is null || current is null) return comparison;

        var available = earlier.GroupBy(MatchKey).ToDictionary(group => group.Key,
            group => new Queue<string>(group.Select(item => item.Id)), StringComparer.Ordinal);
        var paired = new HashSet<string>(StringComparer.Ordinal);
        var matched = new JsonArray();
        var currentOnly = new JsonArray();
        foreach (var item in current)
        {
            if (available.TryGetValue(MatchKey(item), out var candidates) && candidates.TryDequeue(out var id))
            {
                paired.Add(id);
                matched.Add(new JsonObject { ["earlierId"] = id, ["currentId"] = item.Id });
            }
            else currentOnly.Add(item.Id);
        }
        var earlierOnly = new JsonArray();
        foreach (var item in earlier)
            if (!paired.Contains(item.Id)) earlierOnly.Add(item.Id);
        comparison["matched"] = matched;
        comparison["earlierOnly"] = earlierOnly;
        comparison["currentOnly"] = currentOnly;
        return comparison;
    }

    /// <summary>Give a fresh report the same revision-scoped handles as a later read-only inspection.</summary>
    internal static void AttachRevision(JsonObject report, JsonObject revision)
    {
        report["revision"] = revision;
        if (report["goals"] is not JsonArray { Count: > 0 }) return;
        if (report["method"] is JsonObject && report["failures"] is JsonArray failures &&
            Observations(report, Fingerprints(report)) is { } observed)
            report["goals"] = Obligations(observed, failures, null);
        else if (report["unknown"] is JsonObject unknown)
            unknown["goals.id"] = "the entry method or diagnostic evidence was unavailable";
    }

    static string? FailureKind(JsonNode? failure) =>
        failure is JsonObject fields && fields["kind"] is JsonValue value &&
        value.TryGetValue<string>(out var kind) ? kind : null;

    // A shared source location identifies a set of diagnostics, not the one that explains a particular goal.
    static string NextAction(string kind, int[] indices, JsonArray failures)
    {
        if (indices.Length == 0) return kind == "sorry" ? "fill-hole" : "inspect-goal";
        if (indices.Length > 1) return "review-diagnostics";
        var failure = failures[indices[0]] as JsonObject;
        return FailureKind(failure) switch
        {
            FailureReports.UnsupportedExtraction => "review-unsupported",
            FailureReports.ResourceLimit => "review-resource-limit",
            _ when failure?["missing"] is JsonObject missing && missing["shape"] is JsonValue shape &&
                shape.TryGetValue<string>(out var name) && !string.IsNullOrWhiteSpace(name) => "inspect-missing-fact",
            _ => "review-diagnostics"
        };
    }

    static JsonArray Obligations(List<Observation> observed, JsonArray failures, string? selected)
    {
        var byLocation = failures.Select((item, index) => (At: Position(item!["source"]), Index: index))
            .Where(item => item.At.HasValue).ToLookup(item => item.At!.Value, item => item.Index);
        var obligations = new JsonArray();
        foreach (var item in observed)
        {
            if (selected is not null && item.Id != selected) continue;
            var result = item.Goal.DeepClone().AsObject();
            result["id"] = item.Id;
            // A single failing tactic can have several goals. Preserve every diagnostic at that location.
            var indices = byLocation[item.At].ToArray();
            result["diagnostics"] = JsonSerializer.SerializeToNode(indices);
            result["nextAction"] = NextAction(item.Kind, indices, failures);
            obligations.Add(result);
        }
        if (selected is not null && obligations.Count != 1)
            throw new InvalidDataException("Unknown or stale obligation id for this report.");
        return obligations;
    }

    /// <summary>Inspection describes saved observations. Only verification can issue a certificate.</summary>
    internal static JsonObject Inspect(JsonObject report, string? selected, JsonObject? earlier)
    {
        var fingerprints = Fingerprints(report);
        var failures = report["failures"]!.AsArray();
        var observed = Observations(report, fingerprints);
        var goals = Obligations(observed ?? [], failures, selected);
        var (changes, comparison) = Compare(report, fingerprints, observed, earlier);
        var kinds = failures.Select(FailureKind).ToHashSet();
        var observation = kinds.Contains(FailureReports.Refutation) ? "refutation-reported"
            : kinds.Contains(FailureReports.UnsupportedExtraction) ? "unsupported"
            : goals.Count > 0 || kinds.Contains(FailureReports.UnsolvedGoal) ? "unproved"
            : report["goals"] is JsonArray && failures.Count == 0 &&
              report["result"]?.GetValue<string>() == "verified" ? "no-open-goals" : "inconclusive";
        return new JsonObject
        {
            ["schema"] = 1,
            ["observation"] = observation,
            ["theorem"] = report["theorem"]?.DeepClone(),
            ["method"] = report["method"]?.DeepClone(),
            ["profile"] = report["revision"]?["profile"]?.DeepClone(),
            ["fingerprints"] = fingerprints,
            ["changes"] = changes,
            ["goalComparison"] = comparison,
            ["statement"] = report["statement"]?.DeepClone(),
            ["specification"] = report["specification"]?.DeepClone(),
            ["dependencies"] = report["revision"]?["dependencies"]?.DeepClone(),
            ["assumedContracts"] = report["assumedContracts"]?.DeepClone(),
            ["goalsObserved"] = observed is not null,
            ["stage"] = report["stage"]?.DeepClone(),
            ["obligations"] = goals,
            ["diagnostics"] = failures.DeepClone()
        };
    }
}
