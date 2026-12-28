#!/usr/bin/env dotnet
#:property PublishAot=false
#:include CI/VerificationSteps.cs

static string Optional(string key) => Environment.GetEnvironmentVariable(key) ?? "";
static string Input(string key) => Optional(key) is { Length: > 0 } value
    ? value : throw new InvalidDataException("Missing input " + key);

switch (args)
{
    case ["prepare"]:
    case ["run"]:
        Directory.CreateDirectory("artifacts");
        using (var transcript = new StreamWriter("artifacts/verification.log") { AutoFlush = true })
        {
            var log = TextWriter.Synchronized(transcript);
            if (args[0] == "prepare")
                return VerificationSteps.Prepare(VerificationSteps.Library, Optional("DONATED_SHA256"),
                    Optional("REVIEWED_PRODUCER") == "true", Input("GITHUB_OUTPUT"),
                    arguments => VerificationSteps.Dotnet(arguments, log));
            return VerificationSteps.Dotnet([VerificationSteps.Fixtures +
                "/RunVerificationGroup/RunVerificationGroup.dll"], log);
        }
    case ["compare"]:
        return VerificationSteps.CompareExtractors(arguments => VerificationSteps.Dotnet(arguments));
    case ["authenticate"]:
        VerificationSteps.Authenticate(Path.Combine(Input("RUNNER_TEMP"), "verification-tools"),
            Directory.GetCurrentDirectory(), Input("FIXTURE_CHECKSUMS_SHA256"), Input("PRECOMPILED") == "true");
        return 0;
    case ["regression-summary"]:
        VerificationSteps.Coverage("artifacts/CompilerCoverage", Input("GITHUB_STEP_SUMMARY"), includeChanges: false);
        return 0;
    case ["coverage"]:
        VerificationSteps.Coverage("artifacts/CompilerCoverageLatest", Input("GITHUB_STEP_SUMMARY"));
        return 0;
    default:
        throw new ArgumentException("Expected prepare, run, compare, authenticate, regression-summary or coverage.");
}
