using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Text.RegularExpressions;

/// <summary>Only a completed, successful push to this repository's main branch can supply prior artifacts.</summary>
internal sealed partial class ConsumerArtifacts(string repository, Func<string, JsonElement> api)
{
    [GeneratedRegex(@"\A([a-f0-9]{64})-([a-f0-9]{64})\z")]
    private static partial Regex LibrarySuffix { get; }

    [GeneratedRegex(@"\A[1-9][0-9]*-job-[1-9][0-9]*-([a-f0-9]{64})\z")]
    private static partial Regex SupportSuffix { get; }

    internal sealed record Library(long Run, long Id, string Manifest, string Archive);
    internal sealed record Support(long Run, long[] Ids, string[] Digests);
    internal sealed record Sources(Library? Library, Support? Support);

    /// <summary>Separate verifier commits even when the pinned Lean toolchain is unchanged.</summary>
    internal static string Key(string revision, string toolchain) =>
        Convert.ToHexStringLower(SHA256.HashData(Encoding.UTF8.GetBytes(revision + "\n" + toolchain.Trim())));

    bool Trusted(JsonElement run) =>
        run.GetProperty("event").GetString() == "push" && run.GetProperty("head_branch").GetString() == "main" &&
        run.GetProperty("status").GetString() == "completed" &&
        run.GetProperty("conclusion").GetString() == "success" &&
        run.GetProperty("repository").GetProperty("full_name").GetString() == repository &&
        run.GetProperty("head_repository").GetProperty("full_name").GetString() == repository;

    // Check the artifact's run binding as well as the endpoint. A rerun can leave earlier attempts' files behind.
    IEnumerable<(long Id, string Name)> Artifacts(JsonElement run)
    {
        var id = run.GetProperty("id").GetInt64();
        var repo = run.GetProperty("repository").GetProperty("id").GetInt64();
        const int pageSize = 100;
        for (int page = 1; ; page++)
        {
            var listing = api($"repos/{repository}/actions/runs/{id}/artifacts?per_page={pageSize}&page={page}");
            var files = listing.GetProperty("artifacts");
            foreach (var file in files.EnumerateArray())
            {
                var source = file.GetProperty("workflow_run");
                if (file.GetProperty("expired").GetBoolean() || source.GetProperty("id").GetInt64() != id ||
                    source.GetProperty("repository_id").GetInt64() != repo ||
                    source.GetProperty("head_repository_id").GetInt64() != repo ||
                    source.GetProperty("head_branch").GetString() != "main" ||
                    source.GetProperty("head_sha").GetString() != run.GetProperty("head_sha").GetString()) continue;
                yield return (file.GetProperty("id").GetInt64(), file.GetProperty("name").GetString()!);
            }
            if (files.GetArrayLength() < pageSize || page * pageSize >= listing.GetProperty("total_count").GetInt32())
                yield break;
        }
    }

    /// <summary>Explicit cross-run digests still require a trusted producer and a live artifact in that run.</summary>
    internal Library? Check(Library requested)
    {
        var run = api($"repos/{repository}/actions/runs/{requested.Run}");
        return Trusted(run) && run.GetProperty("id").GetInt64() == requested.Run &&
            Artifacts(run).Any(file => file.Id == requested.Id) ? requested : null;
    }

    /// <summary>Find the latest successful push for each input. Keep support from one attempt together.</summary>
    internal Sources Find(long current, string key, bool library, bool support)
    {
        if (!library && !support) return new(null, null);
        var workflow = api($"repos/{repository}/actions/runs/{current}").GetProperty("workflow_id").GetInt64();
        var runs = api($"repos/{repository}/actions/workflows/{workflow}/runs?event=push&branch=main" +
            "&status=success&per_page=5");
        Library? prepared = null;
        Support? restored = null;
        foreach (var run in runs.GetProperty("workflow_runs").EnumerateArray())
        {
            if (!Trusted(run) || run.GetProperty("workflow_id").GetInt64() != workflow) continue;
            var id = run.GetProperty("id").GetInt64();
            var attempt = run.GetProperty("run_attempt").GetInt32();
            if (id == current || id <= 0 || attempt <= 0) continue;
            var libraryPrefix = $"leancil-library-{attempt}-{key}-";
            var supportPrefix = $"leancil-support-{attempt}-{key}-";
            Dictionary<string, long> manifests = new(StringComparer.Ordinal);
            foreach (var (artifact, name) in Artifacts(run))
            {
                if (artifact <= 0) continue;
                if (library && prepared is null && name.StartsWith(libraryPrefix, StringComparison.Ordinal) &&
                    LibrarySuffix.Match(name[libraryPrefix.Length..]) is { Success: true } archive)
                    prepared = new(id, artifact, archive.Groups[1].Value, archive.Groups[2].Value);
                if (support && restored is null && name.StartsWith(supportPrefix, StringComparison.Ordinal) &&
                    SupportSuffix.Match(name[supportPrefix.Length..]) is { Success: true } group)
                    manifests.TryAdd(group.Groups[1].Value, artifact);
            }
            if (manifests.Count > 0) restored = new(id, [.. manifests.Values], [.. manifests.Keys]);
            if ((!library || prepared is not null) && (!support || restored is not null)) break;
        }
        return new(prepared, restored);
    }
}
