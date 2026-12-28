#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

// Metadata indexes, physical image fixtures and binding session checks.
Run(["dotnet", "run", "--file", "Tests/MetadataAssemblyIndexes.cs"]);
Run(["dotnet", "run", "--file", "Tests/ExactMetadataBytes.cs"]);
Run(["dotnet", "run", "--file", "Tests/StrictBindingFixture.cs"]);
Run(["dotnet", "run", "--file", At("Tests/DeepCheckInputs.cs")]);
Run(["dotnet", "run", "--file", At("Tests/DeepSession.cs")]);
Run(["dotnet", "run", "--file", At("Tests/DeepDiagnostics.cs")]);
Run(["dotnet", "run", "--file", At("Tests/ConsumerDeepChecks.cs")]);
