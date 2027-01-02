#!/usr/bin/env dotnet
#:property PublishAot=false
#:include CI/ConsumerJobs.cs
#:include CI/ConsumerHooks.cs
#:include CI/ConsumerReuse.cs

using System.Text.Json;

// The same entry points are used by the reusable workflow and by standalone composite actions.
static string Optional(string key) => Environment.GetEnvironmentVariable(key) ?? "";
static string Input(string key) => Optional(key) is { Length: > 0 } value
    ? value : throw new InvalidDataException("Missing input " + key);
if (args is ["prepare"])
    return ConsumerReuse.Prepare(Input("RUNNER_TEMP"), Input("GITHUB_OUTPUT"),
        Optional("MANIFEST"), Optional("ARCHIVE"));
var root = Input("CONSUMER_ROOT");
switch (args)
{
    case ["before-plan"]:
        return ConsumerHooks.Run(root, Input("HOOK"), "before-plan");
    case ["build"]:
        var package = Optional("PROOF_ROOT") is { Length: > 0 } path
            ? new ConsumerHooks.Package(path, Input("LEANCIL_ROOT"), Input("LEANCIL_REVISION")) : null;
        return ConsumerHooks.Build(root, Optional("HOOK"), Input("LIBRARY"), Input("MANIFEST"), package);
    case ["after-group"]:
        return ConsumerHooks.CheckGroup(root, Input("HOOK"), Input("LEANCIL_RESULTS"));
}
var jobs = new ConsumerJobs(Input("LEANCIL_TOOL"), root, Input("PLANS"), Input("GITHUB_SHA"));
switch (args)
{
    case ["plan"]:
        if (int.Parse(Input("GROUP_TIMEOUT")) < 1)
            throw new InvalidDataException("group-timeout must be a positive number of minutes.");
        var prefixes = ConsumerJobs.AuditPrefixes(Optional("AUDIT_PROJECT"), Optional("AUDIT_MODULE"),
            Optional("AUDIT_PREFIXES"));
        var paths = jobs.ChangedPaths(bool.Parse(Input("CHANGED")), Input("GITHUB_EVENT_NAME"),
            Optional("BASE_SHA"), Optional("HEAD_SHA"));
        var include = jobs.Plan(Input("MANIFEST"), Optional("REGRESSIONS"), int.Parse(Input("LIMIT")),
            Optional("COSTS"), Optional("ONLY"), prefixes.Length != 0, int.Parse(Input("GROUP_COUNT")), paths,
            Optional("PROJECT_FRAMEWORK"));
        var matrix = JsonSerializer.Serialize(new { include });
        var hasWork = include.Length > 0 ? "true" : "false";
        File.AppendAllText(Input("GITHUB_OUTPUT"), $"matrix={matrix}\nhas-work={hasWork}\n");
        return 0;
    case ["run"]:
        var fresh = bool.Parse(Input("FRESH"));
        var group = Input("GROUP");
        ConsumerReuse.Support(fresh, group, Optional("SUPPORT"), Optional("DIGESTS"),
            Environment.SetEnvironmentVariable);
        return jobs.Run(new(int.Parse(Input("CATALOG")), group), Input("OUTPUT"),
            Optional("AUDIT_PROJECT"), Optional("AUDIT_MODULE"), Optional("AUDIT_PREFIXES"), fresh);
    case ["require"]:
        return jobs.Require(Input("DOWNLOADS"), Input("PREFIX"), Input("OUTPUT"),
            Input("GITHUB_STEP_SUMMARY"), Input("MATRIX_RESULT"));
    default:
        throw new ArgumentException(
            "Usage: ConsumerWorkflow.cs before-plan|plan|prepare|build|run|after-group|require");
}
