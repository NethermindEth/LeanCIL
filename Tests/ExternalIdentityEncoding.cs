#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include PreparedLeanFixtures.cs
#:include ../Extractor/ByteLiterals.cs
#:include ../Extractor/ExternalIdentityEvidence.cs

using System.Text;
using System.Text.RegularExpressions;
using Nethermind.LeanCIL;

var directory = At("artifacts/ExternalIdentityEncoding");
Directory.CreateDirectory(directory);
var malformed = new ExternalIdentityEvidence();
malformed.Reference("unpaired\ud800", true);
try
{
    malformed.Emit(new StringBuilder());
    throw new InvalidOperationException("Malformed UTF-16 identity was silently replaced.");
}
catch (InvalidDataException) { }
RequireLeanFixtures("CIL.Extraction.Translation", "CIL.SymbolicExecution", "CIL.Safety.Execution");
var leanPath = directory + Path.PathSeparator + FixtureLeanPath();
var checker = Path.Combine(Run(["lean", "--print-prefix"]).Trim(), "bin",
    OperatingSystem.IsWindows() ? "leanchecker.exe" : "leanchecker");

void Check(string name, string source, bool accepted, string? diagnostic = null)
{
    var path = Path.Combine(directory, name + ".lean");
    File.WriteAllText(path, source);
    var result = Execute(["lean", "--root=" + directory, "-o", Path.ChangeExtension(path, ".olean"), path],
        leanPath: leanPath);
    if ((result.Code == 0) != accepted || accepted && result.Output.Contains("sorryAx", StringComparison.Ordinal) ||
        diagnostic is not null && !result.Output.Contains(diagnostic, StringComparison.Ordinal))
        throw new InvalidOperationException(name + ": " + result.Output);
    if (accepted) Run([checker, name], leanPath: leanPath);
    Console.WriteLine("PASS external identity encoding: " + name);
}

var emitter = new ExternalIdentityEvidence();
var source = new StringBuilder("import CIL.Extraction.Translation\nset_option maxRecDepth 4096\n" +
    "namespace EncodingFixture\nopen CIL\n");
var identities = new[]
{
    "", "ASCII", new string('a', 31) + "λ", new string('b', 30) + "漢",
    new string('c', 29) + "🚀", "embedded\0null", "quote\" and slash\\",
    "System.Runtime, Version=11.0.0.0, Culture=neutral, PublicKeyToken=b03f5f7f11d50a3a::" +
        "System.Boolean System.Runtime.Intrinsics.Vector256::get_IsHardwareAccelerated()"
};
foreach (var identity in identities)
{
    var reference = emitter.Reference(identity, true);
    emitter.Emit(source);
    var literal = "\"" + identity.Replace("\\", "\\\\").Replace("\"", "\\\"").Replace("\0", "\\x00") + "\"";
    source.AppendLine($"theorem {reference}_matches : {reference} = {literal} := rfl");
    source.AppendLine($"#print axioms {reference}_matches");
}
source.AppendLine("end EncodingFixture");
Check("Encoded", source.ToString(), true);
// Every definition carries one proof, however long its identity is.
var emitted = source.ToString();
if (emitted.Split("cil_kernel_rfl").Length - 1 != identities.Length ||
    emitted.Contains("IsValidUTF8", StringComparison.Ordinal))
    throw new InvalidOperationException("An external identity does not have exactly one proof.");
const string refusedBytes = "cil_kernel_rfl: the kernel does not accept the two sides as equal";
foreach (var (name, code) in new[] { ("InvalidUtf8", "0xFF53434949"), ("ChangedByte", "0x4153434948") })
{
    var changedCode = emitted.Replace("fixedBytes 5 0x4153434949", "fixedBytes 5 " + code, StringComparison.Ordinal);
    if (changedCode == emitted) throw new InvalidOperationException("Byte mutation did not apply: " + name);
    Check(name, changedCode, false, refusedBytes);
}
var shortened = emitted.Replace("fixedBytes 5 0x4153434949", "fixedBytes 4 0x41534349", StringComparison.Ordinal);
if (shortened == emitted) throw new InvalidOperationException("Truncation did not apply.");
Check("TruncatedBytes", shortened, false, refusedBytes);

var extraction = Path.Combine(directory, "Extraction");
Run(Extract("extract", At("Examples/Assembly/bin/Examples.dll"), "Examples",
    "Examples.IntegerMath::AbsInt64(long)", extraction));
var compiled = File.ReadAllText(Path.Combine(extraction, "Extracted.lean"));
Check("CompiledHelper", compiled, true);
var definition = FirstIdentity.Match(compiled);
if (!definition.Success) throw new InvalidOperationException("Missing compiled helper identity.");
var original = IdentityText.ReadLiteral(definition.Groups[1].Value);
var forged = original.Replace("::", ":!", StringComparison.Ordinal);
if (original == forged) throw new InvalidOperationException("Identity mutation did not apply.");
// The forged definition carries a valid proof, so rejection must come from scalar call matching.
var forgedIdentity = new ExternalIdentityEvidence();
forgedIdentity.Reference(forged, true);
var forgedDefinition = new StringBuilder();
forgedIdentity.Emit(forgedDefinition);
var changed = compiled.Replace(definition.Value, forgedDefinition.ToString().TrimEnd(), StringComparison.Ordinal);
Check("ChangedHelper", changed, false, "Extraction.ScalarFlowValid");

partial class Program
{
    [GeneratedRegex("""(?m)^def externalIdentity0 : String := Extraction\.storedString .* """ +
        """("(?:\\.|[^"\\])*") \(by cil_kernel_rfl\)""")]
    private static partial Regex FirstIdentity { get; }
}
