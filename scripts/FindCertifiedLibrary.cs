#!/usr/bin/env dotnet
#:property PublishAot=false
#:include CI/CertifiedLibraryDonor.cs
#:include CI/VerificationRuns.cs

using static VerificationRuns;

// A PR run donates once its prepare job succeeded, even if its suites failed. That job's own code
// built the library and printed its digest; PrepareLibrary --reuse rechecks both.
var options = new Dictionary<string, string>(StringComparer.Ordinal);
for (var i = 0; i < args.Length; i++)
{
    if (args[i] is not ("--repository" or "--workflow" or "--head" or "--base" or "--output" or "--event" or
        "--pull-request") || i + 1 == args.Length)
        throw new ArgumentException("Usage: FindCertifiedLibrary.cs --repository <owner/name> --workflow <file> " +
            "--output <file> --head <commit> --base <commit> [--event <event>] [--pull-request <number>]");
    options[args[i]] = args[++i];
}
string repository = options["--repository"], workflow = options["--workflow"], output = options["--output"];
var actions = new VerificationRuns(repository, workflow, Warning);
var selected = actions.Find(CertifiedLibraryDonor.Candidates(() => actions.Runs(options["--head"], ""),
    PullAncestorRuns, MergedPullRuns,
    () => actions.Runs(Revision(options["--base"]), "&event=push&branch=main"),
    RecentMainRuns));
if (selected is null)
    Console.WriteLine("No certified library to reuse; building from sources.");
else
{
    // Run metadata, not the donated bytes, decides whether the producer ran reviewed code.
    var reviewed = actions.Reviewed(selected.Run);
    File.AppendAllText(output,
        $"run-id={selected.Run}\nartifact-id={selected.Artifact}\nmanifest-sha256={selected.Digest}\n" +
        $"archive-sha256={selected.ArchiveDigest}\nreviewed-producer={(reviewed ? "true" : "false")}\n");
    Console.WriteLine($"Reusing artifact {selected.Artifact} from run {selected.Run} " +
        $"with manifest SHA256 {selected.Digest}");
    Console.WriteLine(reviewed ? "The donor ran reviewed producer code; reuse skips kernel replay."
        : "The donor may have run unreviewed producer code; reuse kernel-replays the library.");
}

void Warning(string message) => Console.WriteLine("::warning::" + message);

// The exact base may have skipped preparation or reused a library without republishing it.
IEnumerable<long> RecentMainRuns() => CertifiedLibraryDonor.Available("Recent main runs", () =>
    CertifiedLibraryDonor.RecentMainRuns(actions.Api(
        $"repos/{repository}/actions/workflows/{workflow}/runs?per_page={RunsPerCommit}" +
        "&event=push&branch=main&status=success"), repository, RunsPerCommit), Warning);

IEnumerable<long> PullAncestorRuns()
{
    if (options.GetValueOrDefault("--event") != "pull_request" ||
        !int.TryParse(options.GetValueOrDefault("--pull-request"), out var pull) || pull <= 0) return [];
    return CertifiedLibraryDonor.Available("Earlier PR libraries", () =>
    {
        var request = actions.Api($"repos/{repository}/pulls/{pull}");
        var head = request.GetProperty("head");
        if (head.GetProperty("repo").GetProperty("full_name").GetString() != repository ||
            head.GetProperty("sha").GetString() != options["--head"]) return Array.Empty<long>();
        var branch = Uri.EscapeDataString(head.GetProperty("ref").GetString()!);
        var previous = actions.Api($"repos/{repository}/actions/workflows/{workflow}/runs?per_page={RunsPerCommit}" +
            "&event=pull_request&branch=" + branch);
        return CertifiedLibraryDonor.PullAncestors(previous, repository, pull, options["--head"],
            commit => actions.Api($"repos/{repository}/compare/{commit}...{options["--head"]}")
                .GetProperty("status").GetString() == "ahead", RunsPerCommit);
    }, Warning);
}

IEnumerable<long> MergedPullRuns()
{
    if (options.GetValueOrDefault("--event") != "push") return [];
    return CertifiedLibraryDonor.Available("Merged PR libraries", () =>
        CertifiedLibraryDonor.MergedHeads(repository, options["--head"], actions.Api)
            .SelectMany(head => actions.Runs(head, "&event=pull_request")), Warning);
}
