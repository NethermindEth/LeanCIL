#!/usr/bin/env dotnet
#:property PublishAot=false
#:include CI/ConsumerJobs.cs

// The same entry points are used by the reusable workflow and by standalone composite actions.
static string Optional(string key) => Environment.GetEnvironmentVariable(key) ?? "";
static string Input(string key) => Optional(key) is { Length: > 0 } value
    ? value : throw new InvalidDataException("Missing input " + key);
var jobs = new ConsumerJobs(Input("LEANCIL_TOOL"), Input("CONSUMER_ROOT"), Input("PLANS"), Input("GITHUB_SHA"));
switch (args)
{
    case ["plan"]:
        if ((Optional("AUDIT_PROJECT") == "") != (Optional("AUDIT_MODULE") == ""))
            throw new InvalidDataException("Specify both audit-project and audit-module.");
        var matrix = jobs.Plan(Input("MANIFEST"), Optional("REGRESSIONS"), int.Parse(Input("LIMIT")),
            Optional("COSTS"), Optional("ONLY"), Optional("AUDIT_MODULE") != "");
        File.AppendAllText(Input("GITHUB_OUTPUT"), "matrix=" + matrix + "\n");
        return 0;
    case ["run"]:
        return jobs.Run(new(int.Parse(Input("CATALOG")), Input("GROUP")), Input("OUTPUT"),
            Optional("AUDIT_PROJECT"), Optional("AUDIT_MODULE"), bool.Parse(Input("FRESH")));
    case ["require"]:
        return jobs.Require(Input("DOWNLOADS"), Input("PREFIX"), Input("OUTPUT"),
            Input("GITHUB_STEP_SUMMARY"), Input("MATRIX_RESULT"));
    default: throw new ArgumentException("Usage: ConsumerWorkflow.cs plan|run|require");
}
