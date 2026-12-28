#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

// The span and array fixtures exercise independent extracted methods.
RunFixturesConcurrently(
[
    ("Tests/MarshaledMemory.cs", "Byte-span transfer checks"),
    ("Tests/ReinterpretedSpans.cs", "Span reinterpretation checks"),
    ("Tests/SpanCopies.cs", "Span copy checks"),
    ("Tests/SpanSequenceEqual.cs", "Span comparison checks"),
    ("Tests/StaticSpans.cs", "Static byte span checks"),
    ("Tests/ViewAccessors.cs", "View accessor checks"),
    ("Tests/BinarySpans.cs", "Endian span checks"),
    ("Tests/SpanSearch.cs", "Span search checks"),
    ("Tests/SpanReverse.cs", "Span reversal checks"),
    ("Tests/AggregateSpans.cs", "Aggregate span checks"),
    ("Tests/SpanConstructors.cs", "Span constructor checks"),
    ("Tests/AggregateSpanFill.cs", "Aggregate fill checks"),
    ("Tests/AggregateArrays.cs", "Aggregate array checks"),
    ("Tests/ArrayResults.cs", "Array result checks"),
    ("Tests/SpanReferences.cs", "Span reference checks")
]);
