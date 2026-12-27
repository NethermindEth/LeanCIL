using System.Diagnostics;
using System.IO.Compression;
using System.Text.Json;
using System.Text.RegularExpressions;

/// <summary>Finds artifacts of the verification workflow by commit and producer job.</summary>
internal sealed class VerificationRuns(string repository, string workflow, Action<string> warning)
{
    internal const int RunsPerCommit = 10;

    internal JsonElement Api(string path) => JsonSerializer.Deserialize<JsonElement>(Gh(path));

    string RunPath(long run) => $"repos/{repository}/actions/runs/{run}";

    // An empty or abbreviated commit would match unrelated runs instead of none.
    internal IEnumerable<long> Runs(string commit, string filter) => Regex.IsMatch(commit, "^[0-9a-f]{40}$")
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
            job => Gh($"repos/{repository}/actions/jobs/{job}/logs", null, "--allow-escape-sequences"),
            DateTimeOffset.UtcNow, warning, producer);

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
            Gh($"repos/{repository}/actions/artifacts/{selected.Artifact}/zip", archive, "--allow-escape-sequences");
            using var zip = ZipFile.OpenRead(archive);
            var rows = zip.GetEntry("proof-cost-rows.json")
                ?? throw new InvalidDataException($"No rows file in artifact {selected.Artifact}");
            rows.ExtractToFile(path, overwrite: true);
            return (path, selected.Digest);
        }
        finally { File.Delete(archive); }
    }

    static string Gh(string path, string? destination = null, params string[] flags) =>
        CertifiedLibraryDonor.Request(() => Send(path, destination, flags), Thread.Sleep);

    static (int ExitCode, string Output, string Error) Send(string path, string? destination, string[] flags)
    {
        var start = new ProcessStartInfo("gh")
        {
            RedirectStandardOutput = true,
            RedirectStandardError = true,
            UseShellExecute = false,
            CreateNoWindow = true
        };
        string[] arguments = ["api", "-H", "X-GitHub-Api-Version: 2022-11-28", .. flags, path];
        foreach (string arg in arguments) start.ArgumentList.Add(arg);
        using var process = Process.Start(start) ?? throw new InvalidOperationException("Could not start gh");
        var stderr = process.StandardError.ReadToEndAsync();
        var stdout = "";
        if (destination is null) stdout = process.StandardOutput.ReadToEnd();
        else
        {
            using var output = File.Create(destination);
            process.StandardOutput.BaseStream.CopyTo(output);
        }
        process.WaitForExit();
        return (process.ExitCode, stdout, $"gh api {path} failed: {stderr.Result.Trim()}");
    }
}
