#:include ActionsApi.cs

using System.Diagnostics;
using System.IO.Compression;
using System.Text.Json;
using System.Text.RegularExpressions;

/// <summary>Finds artifacts of the verification workflow by commit and producer job.</summary>
internal sealed partial class VerificationRuns(string repository, string workflow, Action<string> warning)
{
    [GeneratedRegex(@"\A[0-9a-f]{40}\z")]
    private static partial Regex RevisionPattern { get; }

    internal const int RunsPerCommit = 10;

    /// <summary>Resolve the run's checkout or its first parent for donor and proof cost lookup.</summary>
    internal static string Revision(string revision)
    {
        if (revision is not ("HEAD" or "HEAD^1")) return revision;
        var start = new ProcessStartInfo("git") { RedirectStandardOutput = true };
        start.ArgumentList.Add("rev-parse");
        start.ArgumentList.Add(revision);
        start.Environment.Remove("GH_TOKEN");
        using var process = Process.Start(start) ?? throw new IOException("Could not start Git.");
        var sha = process.StandardOutput.ReadToEnd().Trim();
        process.WaitForExit();
        if (process.ExitCode != 0 || !RevisionPattern.IsMatch(sha))
            throw new InvalidDataException("Could not resolve " + revision);
        return sha;
    }

    static readonly HttpClient Client = ActionsApi.CreateClient();
    readonly ActionsApi api = new(repository, Environment.GetEnvironmentVariable("GH_TOKEN") ?? "", Client);

    internal JsonElement Api(string path) => api.ReadRepository(path);

    string RunPath(long run) => $"repos/{repository}/actions/runs/{run}";

    // An empty or abbreviated commit would match unrelated runs instead of none.
    internal IEnumerable<long> Runs(string commit, string filter) => RevisionPattern.IsMatch(commit)
        ? CertifiedLibraryDonor.Available("Commit " + commit, () =>
            Api($"repos/{repository}/actions/workflows/{workflow}/runs?per_page={RunsPerCommit}" +
                $"&head_sha={commit}{filter}").GetProperty("workflow_runs").EnumerateArray()
                .Select(run => run.GetProperty("id").GetInt64()), warning)
        : [];

    internal bool Reviewed(long run) => CertifiedLibraryDonor.Available("Run " + run, () =>
        new[] { CertifiedLibraryDonor.ReviewedProducer(Api(RunPath(run)), repository,
            path => Api($"repos/{repository}/{path}"), warning) }, warning).FirstOrDefault();

    internal CertifiedLibraryDonor.Selection? Find(IEnumerable<long> runs,
        CertifiedLibraryDonor.Producer? producer = null) =>
        CertifiedLibraryDonor.Find(runs, (run, suffix) => Api(RunPath(run) + suffix),
            api.JobLog, DateTimeOffset.UtcNow, warning, producer);

    // Only the main push of this commit can supply rows. The consumer checks the logged
    // digest, commit and measurer before using any source in the file.
    internal (string Path, string Digest)? ProofCostRows(string commit, string directory)
    {
        var selected = Find(Runs(commit, "&event=push&branch=main").Where(Reviewed),
            CertifiedLibraryDonor.ProofCostRows);
        if (selected is null) return null;

        Console.WriteLine($"Proof cost rows for {commit} from run {selected.Run}, artifact {selected.Artifact}");
        Directory.CreateDirectory(directory);
        var path = Path.Combine(directory, commit + ".json");
        var archive = path + ".zip";
        try
        {
            if (!api.TryDownload(selected.Artifact, archive, warning)) return null;
            using var zip = ZipFile.OpenRead(archive);
            var rows = zip.GetEntry("proof-cost-rows.json")
                ?? throw new InvalidDataException($"No rows file in artifact {selected.Artifact}");
            rows.ExtractToFile(path, overwrite: true);
            return (path, selected.Digest);
        }
        finally { File.Delete(archive); }
    }
}
