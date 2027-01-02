using System.Diagnostics;

partial class Program
{
    /// <summary>Bind this release job to its checkout, toolchain and workflow invocation.</summary>
    static ReleaseProvenance WorkflowProvenance(string sourceKey)
    {
        static string Required(string name) => Environment.GetEnvironmentVariable(name) is { Length: > 0 } value
            ? value : throw new InvalidDataException("Missing producer input " + name);

        var revision = Required("GITHUB_SHA");
        var workflow = Required("GITHUB_WORKFLOW_REF");
        var expected = Required("GITHUB_REPOSITORY") + ReleaseWorkflowPath + Required("GITHUB_REF");
        var workflowSha = Required("GITHUB_WORKFLOW_SHA");
        if (workflow != expected || workflowSha != revision)
            throw new InvalidDataException("Unexpected certified library release workflow or revision.");
        using var git = Process.Start(new ProcessStartInfo("git")
        {
            ArgumentList = { "rev-parse", "--verify", "HEAD" },
            WorkingDirectory = Root, RedirectStandardOutput = true, UseShellExecute = false
        })!;
        var head = git.StandardOutput.ReadToEnd().Trim();
        git.WaitForExit();
        if (git.ExitCode != 0 || head != revision)
            throw new InvalidDataException("The checkout differs from the release revision.");
        return new(revision, sourceKey, File.ReadAllText(At("lean-toolchain")).Trim(), workflow,
            workflowSha, Required("GITHUB_RUN_ID"), Required("GITHUB_EVENT_NAME"));
    }
}
