#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include PreparedLeanFixtures.cs

if (args is not ([] or ["--prepare-only"]))
    throw new ArgumentException("Usage: ExtractionCalls.cs [--prepare-only]");
using var fixtures = new Program();
fixtures.PrepareLeanFixtures(
    "Tests.CoreStringLength", "Tests.CoreExceptionHResult", "Tests.CoreMonitor",
    "Tests.CoreHeaderPointer", "Tests.PercentRuntime", "Tests.ThrowEvidence",
    "Tests.ExceptionLineage");
if (args is ["--prepare-only"]) return;

RunFixturesConcurrently(
[
    ("Tests/Throws.cs", "Throws"),
    ("Tests/Guards.cs", "Guards"),
    ("Tests/CallSiteAgreement.cs", "CallSiteAgreement"),
    ("Tests/ExceptionClasses.cs", "ExceptionClasses"),
    ("Tests/FaultHandlers.cs", "FaultHandlers")
]);
