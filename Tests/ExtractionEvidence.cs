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
    throw new ArgumentException("Usage: ExtractionEvidence.cs [--prepare-only]");
using var fixtures = new Program();
fixtures.PrepareLeanFixtures(
    "Tests.MetadataBuilder", "Tests.BodyEncoding", "Tests.ExtractionLayout",
    "Tests.ExtractionParameters", "Tests.FeatureEvidence", "Tests.CallDecoding",
    "Tests.ScalarEvidence", "Tests.LayoutCoverage", "Tests.TypeTestEvidence",
    "Tests.ImportEvidence", "Tests.ImportedLayouts", "Tests.AssemblyPins",
    "Tests.ExtractionGenerics");
if (args is ["--prepare-only"]) return;
// PreparedLeanFixturesTests creates and deletes temporary Lean files under Tests/, so run it
// before concurrent fixtures snapshot the checkout inputs.
RunFixturesConcurrently([("Tests/PreparedLeanFixturesTests.cs", "PreparedLeanFixturesTests")]);

RunFixturesConcurrently(
[
    ("Tests/RejectedEvidenceTests.cs", "RejectedEvidenceTests"),
    ("Tests/ExternalIdentityEncoding.cs", "UTF-8 metadata identity certificates"),
    ("Tests/LayoutEvidence.cs", "LayoutEvidence"),
    ("Tests/ParameterEvidence.cs", "ParameterEvidence"),
    ("Tests/GenericEvidence.cs", "GenericEvidence"),
    ("Tests/FeatureEvidence.cs", "FeatureEvidence"),
    ("Tests/TypeTests.cs", "TypeTests"),
    ("Tests/TranslationAudit.cs", "TranslationAudit"),
    ("Tests/MetadataDifferential.cs", "MetadataDifferential"),
    ("Tests/PrimitiveCompare.cs", "PrimitiveCompare"),
    ("Tests/Nullables.cs", "Nullables"),
    ("Tests/InlineArrays.cs", "InlineArrays")
]);
