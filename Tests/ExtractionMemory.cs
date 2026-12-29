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
    throw new ArgumentException("Usage: ExtractionMemory.cs [--prepare-only]");
using var fixtures = new Program();
fixtures.PrepareLeanFixtures(
    "Tests.SpanEvidence", "Tests.SpanViews", "Tests.MemorySpanExecution",
    "Tests.ManagedPointerValues", "Tests.PrimitiveArrays", "Tests.ArrayElementReferences",
    "Tests.ReadOnlyArrayReferences", "Tests.ReferenceTests", "Tests.PointerOperations",
    "Tests.Objects", "Tests.StaticValueEvidence");
if (args is ["--prepare-only"]) return;

RunFixturesConcurrently(
[
    ("Tests/StaticValues.cs", "StaticValues"),
    ("Tests/StaticArrays.cs", "StaticArrays"),
    ("Tests/StaticScalarValues.cs", "StaticScalarValues"),
    ("Tests/PrimitiveArrays.cs", "Supplied primitive arrays"),
    ("Tests/ArrayElementReferences.cs", "Array element references"),
    ("Tests/ReadOnlyArrayReferences.cs", "Readonly array references"),
    ("Tests/ReadOnlyReturns.cs", "Readonly returns"),
    ("Tests/SpanHomeReads.cs", "Span locals read through their addresses"),
    ("Tests/ReadOnlyMemories.cs", "Byte memories agree with the CLR"),
    ("Tests/SpanTables.cs", "SpanTables"),
    ("Tests/MemorySpans.cs", "MemorySpans"),
    ("Tests/ReferenceInstructions.cs", "ReferenceInstructions"),
    ("Tests/PointerOperations.cs", "PointerOperations"),
    ("Tests/Objects.cs", "Objects"),
    ("Tests/ClassStructFields.cs", "ClassStructFields"),
    ("Tests/Lists.cs", "Lists")
]);
