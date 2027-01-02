#!/usr/bin/env dotnet
#:property PublishAot=false
#:property AssemblyName=LeanCIL.IdentityTests
#:project ../Extractor/Extractor.csproj
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/CI/ConsumerJobs.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ContractSidecars.cs
#:package Mono.Cecil

extern alias IdentityExtractor;

using System.Diagnostics;
using System.Text.Json;
using System.Text.Json.Nodes;
using System.Text.Json.Serialization;
using Mono.Cecil;
using Mono.Cecil.Cil;

CheckContractSpineScaling();
CheckProcessInitDiagnostics();
CheckGateClaims();
CheckOutlineParameters();
if (args is ["--spine-only"]) return;

// One fixture project builds every case of `First` from its FixtureCase property; `Second` is a prebuilt
// assembly from another project, so selection by project directory has something to leave out.
var cli = new[] { "dotnet", ExtractorPath };
var directory = At("artifacts/ProofGates-" + Guid.NewGuid().ToString("N"));
var package = Path.Combine(directory, "Package");
var fixture = Path.Combine(directory, "Fixture");
var second = Path.Combine(directory, "Second");
foreach (var path in new[] { package, fixture, second }) Directory.CreateDirectory(path);
File.WriteAllText(Path.Combine(fixture, "Gates.csproj"), """
    <Project Sdk="Microsoft.NET.Sdk">
      <PropertyGroup>
        <TargetFramework>net11.0</TargetFramework>
        <Optimize>true</Optimize>
        <DefineConstants>$(DefineConstants);$(FixtureCase)</DefineConstants>
      </PropertyGroup>
    </Project>
    """);
File.WriteAllText(Path.Combine(fixture, "First.cs"), """
    public static class Methods
    {
    #if Baseline
        public static ulong First(ulong x, ulong y) => unchecked(x + y);
    #elif Reordered
        public static ulong First(ulong x, ulong y) => unchecked(y + x);
    #elif WrongXor
        public static ulong First(ulong x, ulong y) => x ^ y;
    #elif WrongSub
        public static ulong First(ulong x, ulong y) => unchecked(x - y);
    #elif Absent
        public static ulong Other(ulong x, ulong y) => x;
    #else
    #error FixtureCase names no fixture case.
    #endif
    }
    """);
File.WriteAllText(Path.Combine(second, "Second.csproj"), """
    <Project Sdk="Microsoft.NET.Sdk">
      <PropertyGroup><TargetFramework>net11.0</TargetFramework><Optimize>true</Optimize></PropertyGroup>
    </Project>
    """);
// Second inlines a constant of Switches.cs, whose change leaves no sequence point in Second's own source.
File.WriteAllText(Path.Combine(second, "Second.cs"), "public static class Methods { public static ulong Second(" +
    "ulong x, ulong y) { if (Switches.Subtract) return unchecked(x - y); return x; } }");
File.WriteAllText(Path.Combine(second, "Switches.cs"),
    "public static class Switches { public const bool Subtract = true; }");
// Defaults.cs declares an optional default, behind an attribute argument, whose implementation is in Reads.cs, so
// Defaults.cs has no sequence point; Callers.cs omits the argument, so the default is copied into its IL.
File.WriteAllText(Path.Combine(second, "Defaults.cs"), "using System.ComponentModel;\npublic static partial class " +
    "Defaults { public static partial int Read([Description(\"n\")] int n = 3); }");
File.WriteAllText(Path.Combine(second, "Reads.cs"),
    "public static partial class Defaults { public static partial int Read(int n) => n; }");
File.WriteAllText(Path.Combine(second, "Callers.cs"),
    "public static class Callers { public static int Defaulted() => Defaults.Read(); }");
// Spare.cs holds a method of the same assembly that no gate reaches, so changing it selects nothing.
File.WriteAllText(Path.Combine(second, "Spare.cs"),
    "public static class Spare { public static ulong Unused(ulong x) => x; }");
// A binding catalog generates the gates of Third, one per profile.
File.WriteAllText(Path.Combine(second, "Third.cs"),
    "public static class Thirds { public static ulong Third(ulong x, ulong y) => unchecked(x * y); }");
File.WriteAllText(Path.Combine(second, "Scale.cs"), """
    public static class Scale
    {
        public static ulong Twice(ulong value, ref ulong slot) => unchecked(value * 2);
        public static ulong Increment(ulong value, ref ulong slot) => unchecked(value + 1);
        public static ulong Overflow(ulong value, ref ulong slot) =>
            value > ulong.MaxValue / 2 ? throw new System.OverflowException() : unchecked(value + value);
        public static ulong Clobber(ulong value, ref ulong slot)
        {
            slot = value;
            return unchecked(value + value);
        }
    }
    """);
Run(["dotnet", "build", second, "-c", "Release", "-o", Path.Combine(second, "output")]);

File.Copy(At("lean-toolchain"), Path.Combine(package, "lean-toolchain"));
File.WriteAllText(Path.Combine(package, "lakefile.toml"),
    "name = \"gates-fixture\"\n[[require]]\nname = \"leancil\"\ngit = " +
    JsonSerializer.Serialize(Root.Replace('\\', '/')) + "\nrev = " +
    JsonSerializer.Serialize(Run(["git", "rev-parse", "HEAD"]).Trim()) +
    "\n[[lean_lib]]\nname = \"FirstSupport\"\n[[lean_lib]]\nname = \"SecondSupport\"\n" +
    "[[lean_lib]]\nname = \"ScaleSupport\"\n");
Run(["lake", "update"], package);
// This tactic reads past the end of an array; Lean prints a panic and the proof continues.
const string PastEnd = """
    open Lean Elab Tactic in
    /-- Reads the second entry of an empty array, as a tactic that assumed a longer term would. -/
    elab "read_past_end" : tactic => do
      let entries : Array Nat := #[]
      if entries[1]! == 7 then logInfo "seven"
    """;
string ArithmeticContract(string name, string operation) => $$"""
    /-- The extracted method returns wrapping arithmetic of its arguments and keeps caller memory. -/
    def {{name}}.contract : MethodContract (CIL.W64 × CIL.W64) where
      args input := [.scalar (.i64 input.1), .scalar (.i64 input.2)]
      pre _ _ := True
      footprint _ := []
      post input initial final values :=
        final = initial.enterActivation ∧ values = [.scalar (.i64 (input.1 {{operation}} input.2))]
    """;
string Correctness(string name, string support, string operation, string prefix = "", string tactic = "",
    bool sharedContract = false) => $$"""
    import Extracted
    import CIL.Safety.SymbolicExecution
    import CIL.Safety.MethodContract
    import {{support}}Support
    open CIL.Safety
    {{prefix}}
    {{(sharedContract ? "" : ArithmeticContract(name, operation))}}
    /-- The extracted method meets its contract in arbitrary caller memory. -/
    theorem {{name}}.correctness : {{name}}.contract.Holds Extracted.program 0 := by
      rintro ⟨left, right⟩ memory -
      refine MethodContract.Holds.intro (c := {{name}}.contract) (input := (left, right)) memory.enterActivation
        [.scalar (.i64 (left {{operation}} right))] ?_ (Confined.enterActivation _ memory) ⟨rfl, rfl⟩
      dsimp only [{{name}}.contract]
      {{tactic}}cil_checked_steps []
      all_goals simp only [BitVec.add_comm]
    #print axioms {{name}}.correctness
    """ + "\n";
foreach (var name in new[] { "First", "Second" })
    File.WriteAllText(Path.Combine(package, name + "Support.lean"),
        $"theorem {name}.support : True := True.intro\n#print axioms {name}.support\n");
File.WriteAllText(Path.Combine(package, "First.lean"), Correctness("First", "First", "+"));
File.WriteAllText(Path.Combine(package, "Second.lean"), Correctness("Second", "Second", "-"));
File.WriteAllText(Path.Combine(package, "Third.lean.in"), Correctness("Third.@name@", "Second", "*"));
File.WriteAllText(Path.Combine(package, "Third.json"), """
    { "schema": 1, "generatedRoot": "Bindings", "families": [ {
      "template": "Third.lean.in",
      "dimensions": [ [ { "profile": "scalar", "name": "Scalar" }, { "profile": "x64-v3", "name": "Vector" } ] ],
      "gate": { "name": "third-@profile@", "method": "Thirds::Third(ulong,ulong)", "profiles": [ "@profile@" ],
                "proof": "Third@name@.lean", "theorem": "Third.@name@.correctness" } } ] }
    """);
File.WriteAllText(Path.Combine(package, "Reordered.lean"), Correctness("Reordered", "First", "+"));
File.WriteAllText(Path.Combine(package, "Panicking.lean"),
    Correctness("Panicking", "First", "+", PastEnd, "read_past_end\n  "));
File.WriteAllText(Path.Combine(package, "Trivial.lean"), """
    import Extracted
    /-- States nothing about the extracted program, so it verifies against any extraction. -/
    theorem Trivial.holds : True := True.intro
    #print axioms Trivial.holds

    """);
// Weaker.lean strengthens production's precondition, so the kernel must not accept it as production's.
File.WriteAllText(Path.Combine(package, "Weaker.lean"), Correctness("Weaker", "First", "+")
    .Replace("pre _ _ := True", "pre input _ := input.1 = 0"));
// Raw.lean states the run itself, which names no contract, so no variant of its gate can be rejected.
File.WriteAllText(Path.Combine(package, "Raw.lean"), """
    import Extracted
    import CIL.Safety.SymbolicExecution
    open CIL.Safety
    /-- The extracted method computes the wrapping sum in arbitrary caller memory. -/
    theorem Raw.correctness (left right : CIL.W64) (memory : Memory) :
        ∃ fuel, invoke Extracted.program fuel 0 [.scalar (.i64 left), .scalar (.i64 right)]
          memory = .ok (memory.enterActivation, [.scalar (.i64 (left + right))]) := by
      cil_checked_steps []
    #print axioms Raw.correctness

    """);
// WrongEntry.lean states a contract no input meets at index 1, which verifies but is not the entry method's.
File.WriteAllText(Path.Combine(package, "WrongEntry.lean"), """
    import Extracted
    import CIL.Safety.MethodContract
    open CIL.Safety
    /-- No input meets the precondition, so the contract holds at any index. -/
    def WrongEntry.contract : MethodContract (CIL.W64 × CIL.W64) where
      args input := [.scalar (.i64 input.1), .scalar (.i64 input.2)]
      pre _ _ := False
      footprint _ := []
      post _ _ _ _ := True
    /-- The contract at index 1, which is not the entry method's. -/
    theorem WrongEntry.correctness : WrongEntry.contract.Holds Extracted.program 1 :=
      fun _ _ impossible => False.elim impossible
    #print axioms WrongEntry.correctness

    """);
// Definitional.lean names production's `0` through a definition, which the kernel unfolds.
File.WriteAllText(Path.Combine(package, "Definitional.lean"), """
    import Extracted
    import CIL.Safety.SymbolicExecution
    import CIL.Safety.MethodContract
    import FirstSupport
    open CIL.Safety
    /-- The entry method's index. -/
    def Definitional.entry : Nat := 0
    /-- Production's contract, declared again. -/
    def Definitional.contract : MethodContract (CIL.W64 × CIL.W64) where
      args input := [.scalar (.i64 input.1), .scalar (.i64 input.2)]
      pre _ _ := True
      footprint _ := []
      post input initial final values :=
        final = initial.enterActivation ∧ values = [.scalar (.i64 (input.1 + input.2))]
    /-- Production's statement with the entry index named by `Definitional.entry`. -/
    theorem Definitional.correctness :
        Definitional.contract.Holds Extracted.program Definitional.entry := by
      rintro ⟨left, right⟩ memory -
      refine MethodContract.Holds.intro (c := Definitional.contract) (input := (left, right)) memory.enterActivation
        [.scalar (.i64 (left + right))] ?_ (Confined.enterActivation _ memory) ⟨rfl, rfl⟩
      dsimp only [Definitional.contract, Definitional.entry]
      cil_checked_steps []
      all_goals simp only [BitVec.add_comm]
    #print axioms Definitional.correctness

    """);
// The variant's values override the named template's; NOTE spans lines and expands @KIND@, PREFIX expands @SUFFIX@,
// and TAGS repeats with @for ... sep ", "@ ... @end for@.
File.WriteAllText(Path.Combine(package, "Correctness.lean.in"),
    Correctness("Templated", "First", "@OPERATION@",
        prefix: "-- @NOTE@@PREFIX@ [@for TAGS sep \", \"@@LABEL@@end for@]"));
File.WriteAllText(Path.Combine(directory, "plain.json"), """
    { "name": "plain-file", "architecture": "scalar", "nativeWidth": 64, "littleEndian": true,
      "advSimd": false, "sse2": false, "ssse3": false, "sse42": false, "avx": false, "avx2": false,
      "avx512F": false, "avx512FVL": false, "bmi1": false, "sse41": false, "avx512DQ": false,
      "avx512DQVL": false, "bmi2": false, "armBase64": false, "vector256Accelerated": false,
      "x86Base64": false, "vector128Accelerated": false, "avx512Vbmi": false, "aes": false, "armAes": false,
      "armSha3": false, "vector512Accelerated": false }
    """);
// A recorded witness gives inputs whose wrong result differs from the wrapping sum.
var template = Path.Combine(package, "Refutation.lean.in");
string Witness(string name, string statement, string proof, string operation = "+") => $$"""
    import Extracted
    import CIL.Safety.MethodContract
    /-! A witness to the result of an arithmetic variant. -/
    open CIL.Safety
    /-- Production's contract, declared again. -/
    def {{name}}.contract : MethodContract (CIL.W64 × CIL.W64) where
      args input := [.scalar (.i64 input.1), .scalar (.i64 input.2)]
      pre _ _ := True
      footprint _ := []
      post input initial final values :=
        final = initial.enterActivation ∧ values = [.scalar (.i64 (input.1 {{operation}} input.2))]
    /-- The witness inputs make the extracted method return other than the contract's result. -/
    theorem {{name}}.refuted : {{statement}} :=
      {{proof}}.of_return (input := (@LEFT@, @RIGHT@)) (initial := Memory.empty) trivial
        (rfl : invoke Extracted.program 16 0 [.scalar (.i64 @LEFT@), .scalar (.i64 @RIGHT@)]
          Memory.empty = .ok _)
        (by rintro ⟨-, out, rfl, -, wrong⟩; revert wrong; decide)
    #print axioms {{name}}.refuted

    """;
File.WriteAllText(template, Witness("FixtureWitness", "FixtureWitness.contract.Refuted Extracted.program 0", ""));
// Unrelated.lean.in refutes a contract other than production's: the wrapping product, which XOR also misses.
File.WriteAllText(Path.Combine(package, "Unrelated.lean.in"),
    Witness("Unrelated", "Unrelated.contract.Refuted Extracted.program 0", "", "*"));
// Negated.lean.in states the negation of production's contract, which a run the model does not cover can prove.
File.WriteAllText(Path.Combine(package, "Negated.lean.in"), Witness("Negated",
    "¬ Negated.contract.Holds Extracted.program 0", "MethodContract.Refuted.not_holds <| MethodContract.Refuted"));
var witnesses = new Dictionary<string, (ulong Left, ulong Right)>
{
    ["WrongXor"] = (1, 1), ["WrongSub"] = (0, 1), ["Agreeing"] = (0, 0)
};
if ((1UL ^ 1UL) == 1UL + 1UL || unchecked(0UL - 1UL) == 0UL + 1UL || (0UL ^ 0UL) != 0UL + 0UL)
    throw new Exception("A recorded witness does not separate its wrong case from the wrapping sum.");

object Build(string fixtureCase) =>
    new { project = "fixture", properties = new Dictionary<string, string> { ["FixtureCase"] = fixtureCase } };
object Refute(string witness, string? extra = null)
{
    var values = new Dictionary<string, string>
    {
        ["LEFT"] = witnesses[witness].Left.ToString(), ["RIGHT"] = witnesses[witness].Right.ToString()
    };
    if (extra is not null) values[extra] = "0";
    return new { template = "Refutation.lean.in", theorem = "FixtureWitness.refuted", values };
}
var scalar = new[] { "scalar" };
void CheckProofPaths()
{
    var proofs = Directory.CreateDirectory(Path.Combine(package, "Nested")).FullName;
    File.WriteAllText(Path.Combine(proofs, "Subtract.lean"), Correctness("Subtract", "Second", "-"));
    var missing = new (string Name, string Path, string? Module)[]
    {
        ("short", "a", null),
        ("suffix", "Nested/Subtract.txt", null),
        ("empty", "Nested/.lean", null),
        ("absent", "Nested/Absent.lean", "Nested.Absent")
    };
    object Gate(string name, string proof) => new
    {
        name, assembly = "Second/output/Second.dll", method = "Methods::Second(ulong,ulong)", profiles = scalar,
        proof, theorem = "Subtract.correctness"
    };
    var pathManifest = Path.Combine(directory, "paths.json");
    File.WriteAllText(pathManifest, JsonSerializer.Serialize(new
    {
        schema = 1, proofRoot = "Package", outputRoot = "PathOutputs",
        gates = missing.Select(item => Gate(item.Name, item.Path)).Append(Gate("valid", "Nested/Subtract.lean"))
    }));
    var prior = Directory.CreateDirectory(Path.Combine(directory, "PathOutputs", "short",
        ContentKey(scalar[0])[..12], "production")).FullName;
    File.WriteAllText(Path.Combine(prior, "verified.json"), "stale success");
    var run = Execute([.. cli, "gates", pathManifest, "--format", "json"]);
    Expect(run.Code == 1, "Expected invalid proof paths to fail:\n" + run.Output);
    var report = JsonSerializer.Deserialize<JsonElement>(run.Stdout);
    var rows = report.GetProperty("variants").EnumerateArray().ToArray();
    Expect(Text(Row(rows, "production", gate: "short"), "output") == prior,
        "The short proof path must reuse the output with the stale certificate", report);
    var valid = Row(rows, "production", gate: "valid");
    Expect(report.GetProperty("failed").GetInt32() == missing.Length && report.GetProperty("passed").GetInt32() == 1 &&
        Text(valid, "status") == "verified" && File.Exists(Path.Combine(Text(valid, "output")!, "verified.json")),
        "A bad proof path affected the valid nested proof", report);
    foreach (var (name, path, module) in missing)
    {
        var row = Row(rows, "production", gate: name);
        var failure = row.GetProperty("failure");
        var output = Text(row, "output")!;
        var saved = JsonSerializer.Deserialize<JsonElement>(File.ReadAllBytes(Path.Combine(output, "failed.json")));
        var reason = Text(row, "error")!;
        Expect(Text(row, "status") == "failed" && Text(row, "stage") == "proof selection" &&
            Text(failure, "kind") == "invalid-request" && Text(failure, "stage") == "proof selection" &&
            Text(failure, "module") == module && Text(failure, "message") == reason &&
            reason.StartsWith("Proof file not found: ", StringComparison.Ordinal) &&
            reason.EndsWith(path, StringComparison.Ordinal) && JsonElement.DeepEquals(saved, failure) &&
            !File.Exists(Path.Combine(output, "verified.json")), "Incorrect proof selection failure", row);
    }
    Console.WriteLine("PASS invalid proof paths preserve each gate's failure and the valid nested proof");
}
if (args is not (["--project-only"] or ["--candidates-only"] or ["--configuration-only"])) CheckProofPaths();
if (args is ["--proof-paths-only"]) return;

var manifest = Path.Combine(directory, "gates.json");
var results = Path.Combine(directory, "results.json");
var outputs = Path.Combine(directory, "Outputs");
object Trivial = new { proof = "Trivial.lean", theorem = "Trivial.holds" };
void Manifest(bool controls, params object[] extra)
{
    var variants = new List<object>
    {
        new { name = "baseline", build = Build("Baseline"), expect = "certifies", program = "same" },
        new { name = "reordered", build = Build("Reordered"), expect = "certifies", program = "different",
            proof = "Reordered.lean", theorem = "Reordered.correctness" },
        new { name = "wrong-xor", build = Build("WrongXor"), expect = "rejected", program = "different",
            refutation = Refute("WrongXor") },
        new { name = "wrong-sub", build = Build("WrongSub"), profiles = scalar, expect = "rejected",
            program = "different", refutation = Refute("WrongSub") },
        new { name = "definitional", build = Build("Baseline"), profiles = scalar, expect = "certifies",
            proof = "Definitional.lean", theorem = "Definitional.correctness" },
        new { name = "templated", build = Build("Baseline"), profiles = scalar, expect = "certifies",
            proof = new { template = "correctness", values = new Dictionary<string, object>
                {
                    ["OPERATION"] = "+",
                    ["NOTE"] = "Generated from\n-- the @KIND@ template (@KIND@).",
                    ["KIND"] = "correctness",
                    ["SUFFIX"] = "!",
                    ["TAGS"] = new object[]
                    {
                        new Dictionary<string, string> { ["LABEL"] = "v1" },
                        new Dictionary<string, string> { ["LABEL"] = "v2" }
                    }
                } },
            theorem = "Templated.correctness" },
        new { name = "witness-accepted", build = Build("Baseline"), profiles = scalar, expect = "certifies",
            proof = "Trivial.lean", theorem = "Trivial.holds", statement = "independent" },
        new { name = "unchanged-reordered", build = Build("Reordered"), profiles = scalar, expect = "unchanged",
            program = "same", programOf = "reordered" }
    };
    variants.AddRange(extra);
    // Each control fails on one leg; none of these failures may count as a rejection.
    if (controls)
        variants.AddRange(
        [
            new { name = "refutation-fails", build = Build("WrongXor"), profiles = scalar, expect = "rejected",
                refutation = Refute("Agreeing") },
            new { name = "production-verifies", build = Build("Reordered"), profiles = scalar, expect = "rejected",
                refutation = Trivial },
            new { name = "unrelated-refutation", build = Build("WrongXor"), profiles = scalar, expect = "rejected",
                refutation = new { template = "Unrelated.lean.in", theorem = "Unrelated.refuted",
                    values = new Dictionary<string, string> { ["LEFT"] = "1", ["RIGHT"] = "1" } } },
            new { name = "weaker-statement", build = Build("Baseline"), profiles = scalar, expect = "certifies",
                proof = "Weaker.lean", theorem = "Weaker.correctness" },
            new { name = "program-differs", build = Build("WrongXor"), profiles = scalar, expect = "certifies",
                program = "same" },
            new { name = "not-renamed", build = Build("Baseline"), profiles = scalar, expect = "certifies",
                program = "renamed" },
            new { name = "missing-proof", build = Build("WrongXor"), profiles = scalar, expect = "rejected",
                proof = "Missing.lean", theorem = "Missing.correctness", refutation = Refute("WrongXor") },
            new { name = "missing-template", build = Build("WrongXor"), profiles = scalar, expect = "rejected",
                refutation = new { template = "Missing.lean.in", theorem = "FixtureWitness.refuted",
                    values = new Dictionary<string, string> { ["LEFT"] = "1" } } },
            new { name = "unused-value", build = Build("WrongXor"), profiles = scalar, expect = "rejected",
                refutation = Refute("WrongXor", extra: "UNUSED") },
            new { name = "cyclic-template", build = Build("WrongXor"), profiles = scalar, expect = "rejected",
                refutation = new { template = "Refutation.lean.in", theorem = "FixtureWitness.refuted",
                    values = new Dictionary<string, string> { ["LEFT"] = "@RIGHT@", ["RIGHT"] = "@LEFT@" } } },
            new { name = "build-fails", build = Build("Unknown"), profiles = scalar, expect = "rejected",
                refutation = Refute("WrongXor") },
            new { name = "extraction-fails", build = Build("Absent"), profiles = scalar, expect = "rejected",
                refutation = Refute("WrongXor") },
            new { name = "internal-error", build = Build("WrongXor"), profiles = scalar, expect = "rejected",
                proof = "Panicking.lean", theorem = "Panicking.correctness", refutation = Refute("WrongXor") },
            new { name = "negated-refutation", build = Build("WrongXor"), profiles = scalar, expect = "rejected",
                refutation = new { template = "Negated.lean.in", theorem = "Negated.refuted",
                    values = new Dictionary<string, string> { ["LEFT"] = "1", ["RIGHT"] = "1" } } }
        ]);
    File.WriteAllText(manifest, JsonSerializer.Serialize(new
    {
        schema = 1, proofRoot = "Package", outputRoot = "Outputs", generatedRoot = "Generated",
        defaults = new { assembly = "Second/output/Second.dll" }, catalogs = new[] { "Package/Third.json" },
        templates = new Dictionary<string, object>
        {
            ["correctness"] = new { path = "Correctness.lean.in", values = new Dictionary<string, object>
                {
                    ["OPERATION"] = "-", ["NOTE"] = "replaced", ["PREFIX"] = "@SUFFIX@", ["SUFFIX"] = "",
                    ["TAGS"] = Array.Empty<object>()
                } }
        },
        profiles = new Dictionary<string, string> { ["plain"] = "@plain.json" },
        projects = new Dictionary<string, object>
        {
            ["fixture"] = new { path = "Fixture/Gates.csproj", assembly = "Gates.dll",
                properties = new Dictionary<string, string>
                {
                    ["Configuration"] = "Release", ["FixtureCase"] = "Baseline"
                } }
        },
        gates = new object[]
        {
            new { name = "first", build = new { project = "fixture" }, method = "Methods::First(ulong,ulong)",
                profiles = new[] { "scalar", "x64-v3" }, proof = "First.lean", theorem = "First.correctness",
                variants },
            new { name = "second", assembly = "Second/output/Second.dll", method = "Methods::Second(ulong,ulong)",
                profiles = new[] { "scalar", "x64-v3", "plain" }, proof = "Second.lean",
                theorem = "Second.correctness" }
        }.Concat(controls ? new object[]
        {
            new { name = "raw-first", build = new { project = "fixture" }, method = "Methods::First(ulong,ulong)",
                profiles = scalar, proof = "Raw.lean", theorem = "Raw.correctness",
                variants = new object[]
                {
                    new { name = "raw-rejected", build = Build("WrongXor"), expect = "rejected",
                        program = "different", refutation = Refute("WrongXor") }
                } },
            new { name = "helper-first", build = new { project = "fixture" }, method = "Methods::First(ulong,ulong)",
                profiles = scalar, proof = "Trivial.lean", theorem = "Trivial.holds",
                variants = new[] { new { name = "baseline", build = Build("Baseline"),
                    expect = "certifies", program = "same" } } },
            new { name = "wrong-entry", build = new { project = "fixture" }, method = "Methods::First(ulong,ulong)",
                profiles = scalar, proof = "WrongEntry.lean", theorem = "WrongEntry.correctness" }
        } : []).ToArray()
    }));
}
JsonElement[] Gates(int expectedCode, params string[] options)
{
    var result = Execute([.. cli, "gates", manifest, "--results", results, .. options]);
    if (result.Code != expectedCode) throw new Exception("Unexpected gates exit:\n" + result.Output);
    return [.. JsonDocument.Parse(File.ReadAllText(results)).RootElement.GetProperty("rows").EnumerateArray()];
}
string? Text(JsonElement row, string name) =>
    row.GetProperty(name).ValueKind == JsonValueKind.Null ? null : row.GetProperty(name).GetString();
JsonElement Row(IEnumerable<JsonElement> rows, string variant, string profile = "scalar", string gate = "first") =>
    rows.Single(row => Text(row, "gate") == gate && Text(row, "variant") == variant &&
        Text(row, "profile") == profile);
void Expect(bool holds, string message, JsonElement? row = null)
{
    if (!holds) throw new Exception(message + (row is { } shown ? ":\n" + shown : ""));
}
void ExpectChangedPlan(string catalog, string changed, params string[] expected)
{
    var result = Execute([.. cli, "gates", catalog, "--only", "first/scalar/production",
        "--only", "second/scalar/production", "--changed", changed, "--plan", "1", "--format", "json"]);
    Expect(result.Code == 0, $"Planning after a change to {changed} failed:\n" + result.Output);
    var plan = JsonSerializer.Deserialize<JsonElement>(result.Stdout);
    var selected = plan.GetProperty("selected").EnumerateArray().Select(row => row.GetString()!);
    Expect(selected.SequenceEqual(expected), "Unexpected selection for " + changed, plan);
}
void NoRejectedCertificates(IEnumerable<JsonElement> rows)
{
    foreach (var row in rows.Where(row => Text(row, "expect") == "rejected"))
        Expect(!File.Exists(Path.Combine(Text(row, "output")!, "verified.json")),
            "A rejection expectation retained a certificate", row);
}
string Assembly(JsonElement row)
{
    var output = Text(row, "output")!;
    var identity = JsonDocument.Parse(File.ReadAllText(Path.Combine(output, "identity.json"))).RootElement;
    return Path.GetFullPath(identity.GetProperty("assemblyPath").GetString()!, output);
}

string? StatementStatus(JsonElement row) =>
    row.GetProperty("statement") is { ValueKind: JsonValueKind.Object } statement
    ? statement.GetProperty("status").GetString() : null;

string BuildAdditionVariant()
{
    var addition = Directory.CreateDirectory(Path.Combine(directory, "Variants", "Add")).FullName;
    File.Copy(Path.Combine(second, "Second.csproj"), Path.Combine(addition, "Second.csproj"));
    File.WriteAllText(Path.Combine(addition, "Scale.cs"), """
        public static class Scale
        {
            public static ulong Twice(ulong value, ref ulong slot) => unchecked(value + value);
        }
        """);
    Run(["dotnet", "build", addition, "-c", "Release", "-o", Path.Combine(addition, "output")]);
    return Path.Combine(addition, "output", "Second.dll");
}

void WriteDoublingProofs()
{
    File.WriteAllText(Path.Combine(package, "ScaleSupport.lean"), """
        import CIL.Safety.MethodContract
        /-! All implementations must double a word without changing caller memory or throwing. -/
        open CIL.Safety
        /-- Doubling in the natural numbers, reduced to a 64-bit word. -/
        def Scale.twice (value : CIL.W64) : CIL.W64 := BitVec.ofNat 64 (value.toNat * 2)

        /-- Adding a word to itself implements wrapping doubling. -/
        theorem Scale.add_twice (value : CIL.W64) : value + value = Scale.twice value := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, Scale.twice, BitVec.toNat_ofNat, Nat.mul_two]
        #print axioms Scale.add_twice

        /-- Both proofs import this fact but neither needs it. -/
        theorem Scale.twice_zero : Scale.twice 0 = 0 := by decide
        #print axioms Scale.twice_zero

        /-- The caller has a writable word but grants this operation an empty footprint. -/
        def Scale.contract : MethodContract (CIL.W64 × Reference) where
          args input := [.scalar (.i64 input.1), .reference (.address input.2)]
          pre input memory := access memory input.2 8 1 true = .ok ()
          footprint _ := []
          post input _ _ values := values = [.scalar (.i64 (Scale.twice input.1))]
        /-- An initialized caller word whose first byte records a stray store. -/
        def Scale.sample : Memory := {
          allocations := fun id => if id = 0 then some ⟨.callerStack, ⟨8, 8, []⟩, true, [8]⟩ else none
          cells := fun _ _ => ⟨0, true⟩
          views := [⟨0, 0, 8, true, true⟩]
          nextIdentity := 1 }

        """);
    static string Refinement(string name) => $$"""
        import Extracted
        import CIL.Safety.SymbolicExecution
        import ScaleSupport
        /-! Multiplication by two and a single addition implement wrapping doubling. -/
        open CIL.Safety
        /-- The operation returns the doubled word and preserves caller memory. -/
        theorem {{name}}.correctness : Scale.contract.Holds Extracted.program 0 := by
          rintro ⟨value, slot⟩ memory writable
          dsimp only [Scale.contract] at writable
          have formed := access_reference_valid _ _ _ _ _ writable
          refine MethodContract.Holds.intro (c := Scale.contract) (input := (value, slot))
            memory.enterActivation [.scalar (.i64 (value + value))] ?_
            (Confined.enterActivation _ memory)
            (congrArg (fun word => ([.scalar (.i64 word)] : List Value)) (Scale.add_twice value))
          dsimp only [Scale.contract]
          cil_checked_steps [formed]
          all_goals simp only [BitVec.mul_two]
        #print axioms {{name}}.correctness

        """;
    foreach (var name in new[] { "Scale", "ScaleAdd" })
        File.WriteAllText(Path.Combine(package, name + ".lean"), Refinement(name));
}

void CheckCandidateContracts()
{
    WriteDoublingProofs();
    var baseline = Path.Combine(second, "output", "Second.dll");
    var addition = BuildAdditionVariant();
    string Candidate(string name)
    {
        // Give each already compiled method the same entry name without editing its instructions.
        Mutate(baseline, "Scale", "Twice", name, entry =>
        {
            entry.Name = "Production";
            entry.DeclaringType.Methods.Single(method => method.Name == name).Name = "Twice";
        });
        return $"Variants/{name}/Second.dll";
    }
    object Rejected(string name, string reason, string witness)
    {
        var proof = name + ".lean";
        File.WriteAllText(Path.Combine(package, proof), $$"""
            import Extracted
            import ScaleSupport
            /-! A concrete execution violating the doubling contract. -/
            open CIL.Safety
            /-- {{reason}} -/
            theorem {{name}}.refuted : Scale.contract.Refuted Extracted.program 0 :=
              {{witness}}
            #print axioms {{name}}.refuted

            """);
        return new { name = name.ToLowerInvariant(), assembly = Candidate(name), expect = "rejected",
            program = "different", refutation = new { proof, theorem = name + ".refuted" } };
    }
    var variants = new object[]
    {
        new { name = "add", assembly = addition, expect = "certifies", program = "different",
            proof = "ScaleAdd.lean", theorem = "ScaleAdd.correctness" },
        Rejected("Increment", "Incrementing two returns three instead of four.", """
            .of_return (input := (2, ⟨0, 0⟩)) (initial := Scale.sample) rfl
                (rfl : invoke Extracted.program 16 0 (Scale.contract.args (2, ⟨0, 0⟩)) Scale.sample = .ok _)
                (by
                  rintro ⟨-, out, rfl, wrong⟩
                  change ([.scalar (.i64 3)] : List Value) = [.scalar (.i64 4)] at wrong
                  cases wrong)
            """),
        Rejected("Clobber", "The return is correct but the write changes a byte outside the footprint.", """
            .of_return (input := (2, ⟨0, 0⟩)) (initial := Scale.sample) rfl
                (rfl : invoke Extracted.program 16 0 (Scale.contract.args (2, ⟨0, 0⟩))
                  Scale.sample = .ok _) <| by
              rintro ⟨framed, -⟩
              have kept := framed.cells 0 (by decide) 0 (Outside.nil _ _)
              exact absurd kept (by decide)
            """),
        Rejected("Overflow", "Doubling the high bit throws OverflowException instead of returning zero.", """
            .of_fault (input := (0x8000000000000000, ⟨0, 0⟩)) (initial := Scale.sample)
                (observed := 16) (fault := ⟨0, 8, .thrown .overflow⟩) rfl (by decide) rfl
            """)
    };
    File.WriteAllText(manifest, JsonSerializer.Serialize(new
    {
        schema = 1, proofRoot = "Package", outputRoot = "ScaleOutputs",
        gates = new[] { new { name = "double", assembly = baseline, method = "Scale::Twice(ulong,ulong&)",
            profiles = scalar, proof = "Scale.lean", theorem = "Scale.correctness", variants } }
    }));
    var rows = Gates(0);
    foreach (var row in rows) CheckCandidate(row);
    Expect(rows.Select(row => Text(row.GetProperty("candidate"), "assemblySha256")).Distinct().Count() == 5,
        "The five compiled candidates did not identify distinct implementations");
    var add = Row(rows, "add", gate: "double");
    Expect(Text(add, "status") == "verified" && Text(add, "program") == "passed" && StatementStatus(add) == "same",
        "Replacing multiplication by addition failed to certify", add);
    CheckRefinement(Row(rows, "production", gate: "double"), baseline, "Scale.correctness");
    CheckRefinement(add, addition, "ScaleAdd.correctness");
    foreach (var name in new[] { "increment", "clobber", "overflow" }) ExpectRefuted(rows, "double", "scalar", name);
    NoRejectedCertificates(rows);
    Console.WriteLine("PASS doubling comparison checks arithmetic, memory preservation and overflow");
}

void CheckRefinement(JsonElement row, string assembly, string theorem)
{
    var path = Path.Combine(Text(row, "output")!, "verified.json");
    var report = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(path));
    Expect(Text(report, "theorem") == theorem && Text(report, "assemblySha256") == Sha(assembly) &&
        Text(report, "identitySha256") == Text(row.GetProperty("candidate"), "identitySha256"),
        "The certificate did not identify its implementation and refinement theorem", report);
    var support = report.GetProperty("supportTheorems").EnumerateArray().ToArray();
    Expect(support.Length == 1 && Text(support[0], "module") == "ScaleSupport" &&
        Text(support[0], "theorem") == "Scale.add_twice",
        "The certificate must name the shared theorem and omit the unused Scale.twice_zero", report);
    var artifacts = support[0].GetProperty("artifacts");
    Expect(artifacts.TryGetProperty(".olean", out _) &&
        artifacts.EnumerateObject().All(part => Sha256Text(part.Value.GetString())),
        "The shared theorem lacks the compiled support digests", support[0]);
}

void CheckCandidate(JsonElement row)
{
    var candidate = row.GetProperty("candidate");
    var path = Path.Combine(Text(row, "output")!, "identity.json");
    var identity = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(path));
    Expect(Text(candidate, "assemblySha256") == Text(identity, "assemblySha256") &&
        Text(candidate, "identitySha256") == Sha(path) && Text(candidate, "entry") == Text(identity, "entry") &&
        JsonElement.DeepEquals(candidate.GetProperty("profile"), identity.GetProperty("profile")),
        "The implementation or hardware assumptions differed from the checked extraction", row);
}

void CheckConfigurationSelection(string assembly)
{
    // The manifest builds First from Fixture/Gates.csproj but uses a prebuilt Second.dll.
    const string first = "first/scalar/production", other = "second/scalar/production";
    var sdkPin = Path.Combine(directory, "global.json");
    File.Copy(At("global.json"), sdkPin);
    ExpectChangedPlan(manifest, sdkPin, first);
    File.Delete(sdkPin);
    ExpectChangedPlan(manifest, sdkPin, first);
    ExpectChangedPlan(manifest, Path.Combine(second, "global.json"));

    void ExpectInstruction(Code code)
    {
        using var module = ModuleDefinition.ReadModule(assembly);
        var method = module.GetType("Methods").Methods.Single(method => method.Name == "First");
        Expect(method.Body.Instructions.Any(instruction => instruction.OpCode.Code == code),
            "Expected the project response file to select the implementation with " + code);
    }
    var response = Path.Combine(directory, "Directory.Build.rsp");
    File.WriteAllText(response, "-p:DefineConstants=WrongXor");
    ExpectChangedPlan(manifest, response, first);
    ExpectInstruction(Code.Xor);
    File.Delete(response);
    ExpectChangedPlan(manifest, response, first);
    ExpectInstruction(Code.Add);
    ExpectChangedPlan(manifest, Path.Combine(second, "Directory.Build.rsp"));

    foreach (var file in new[] { "Shared.PROPS", "Shared.Targets", "Shared.CSPROJ" })
        ExpectChangedPlan(manifest, Path.Combine(directory, file), first, other);
    foreach (var name in new[] { "lean-toolchain", "lake-manifest.json", "lakefile.toml" })
    {
        var file = Path.Combine(package, name);
        var contents = File.ReadAllBytes(file);
        File.Delete(file);
        try { ExpectChangedPlan(manifest, file, first, other); }
        finally { File.WriteAllBytes(file, contents); }
    }
    Console.WriteLine("PASS changed and removed build and Lake configuration select the affected proofs");
}

if (args is ["--configuration-only"])
{
    Manifest(controls: false);
    CheckConfigurationSelection(Assembly(Gates(0, "--only", "first/scalar/production", "--check").Single()));
    return;
}
if (args is not ["--project-only"]) CheckCandidateContracts();
if (args is ["--candidates-only"]) return;

void CheckProjectOutputs()
{
    var shared = Directory.CreateDirectory(Path.Combine(directory, "Shared")).FullName;
    var builds = Path.Combine(shared, "builds.txt");
    File.WriteAllText(Path.Combine(shared, "First.csproj"), """
        <Project Sdk="Microsoft.NET.Sdk">
          <PropertyGroup>
            <TargetFramework>net11.0</TargetFramework>
            <DefineConstants>$(DefineConstants);Baseline</DefineConstants>
          </PropertyGroup>
          <ItemGroup><Compile Include="../Fixture/First.cs" /></ItemGroup>
          <Target Name="CountBuilds" BeforeTargets="PrepareForBuild">
            <WriteLinesToFile File="$(MSBuildProjectDirectory)/builds.txt" Lines="built" Overwrite="false" />
            <Error Condition="Exists('FailBuild')" Text="Shared build failed" />
          </Target>
          <Target Name="SharedOutputs" AfterTargets="Build">
            <Copy SourceFiles="../Second/output/Second.dll" DestinationFolder="$(OutDir)"
                  Condition="!Exists('OmitSecond')" />
          </Target>
        </Project>
        """);
    object Gate(string name, string project) => new
    {
        name, build = new { project }, method = $"Methods::{project}(ulong,ulong)", profiles = scalar,
        proof = project + ".lean", theorem = project + ".correctness"
    };
    JsonElement[] RunShared(int exit, string initial, string next, params string[] options)
    {
        string[] names = [initial, next];
        File.WriteAllText(manifest, JsonSerializer.Serialize(new
        {
            schema = 1, proofRoot = "Package", outputRoot = "SharedOutputs",
            projects = names.ToDictionary(name => name, name => new
            {
                path = "Shared/First.csproj", assembly = name + ".dll", properties = new { Configuration = "Release" }
            }),
            gates = new[] { Gate(initial, initial), Gate(next, next), Gate("Repeat", "Second") }
        }));
        File.Delete(builds);
        var rows = Gates(exit, options);
        Expect(File.ReadAllLines(builds).Length == 1, "The shared project should build exactly once");
        return rows;
    }
    var both = RunShared(0, "First", "Second");
    var first = Assembly(Row(both, "production", gate: "First"));
    var secondRow = Row(both, "production", gate: "Second");
    var other = Assembly(secondRow);
    var certificate = Path.Combine(Text(secondRow, "output")!, "verified.json");
    Expect(both.Length == 3 && both.All(row => Text(row, "status") == "verified") &&
        Path.GetFileName(first) == "First.dll" && Assembly(Row(both, "production", gate: "Repeat")) == other &&
        other == Path.Combine(Path.GetDirectoryName(first)!, "Second.dll") &&
        File.Exists(other) && File.Exists(certificate), "The rows did not verify their own assemblies");

    var previous = File.ReadAllBytes(certificate);
    JsonElement[] RunWithoutSecond(string initial, string next, params string[] options)
    {
        File.Copy(Path.Combine(second, "output", "Second.dll"), other, overwrite: true);
        File.WriteAllBytes(certificate, previous);
        return RunShared(1, initial, next, options);
    }
    void ExpectBuildFailure(JsonElement row, string diagnostic)
    {
        Expect(Text(row, "status") == "failed" && Text(row, "stage") == "build" &&
            Text(row, "build") == "failed" && Text(row, "error")!.Contains(diagnostic, StringComparison.Ordinal) &&
            !File.Exists(Path.Combine(Text(row, "output")!, "verified.json")) && !File.Exists(other),
            "Expected a build failure with no stale certificate or assembly", row);
    }
    File.WriteAllText(Path.Combine(shared, "OmitSecond"), "");
    foreach (var (initial, next) in new[] { ("First", "Second"), ("Second", "First") })
    {
        var rows = RunWithoutSecond(initial, next);
        var valid = Row(rows, "production", gate: "First");
        Expect(Text(valid, "status") == "verified" && Assembly(valid) == first,
            "An absent sibling output prevented verification", valid);
        ExpectBuildFailure(Row(rows, "production", gate: "Second"), "Second.dll");
        ExpectBuildFailure(Row(rows, "production", gate: "Repeat"), "Second.dll");
    }
    var only = RunWithoutSecond("First", "Second", "--only", "Second").Single();
    Expect(Text(only, "gate") == "Second", "The missing row was not selected", only);
    ExpectBuildFailure(only, "Second.dll");

    File.WriteAllText(Path.Combine(shared, "FailBuild"), "");
    var failed = RunWithoutSecond("First", "Second");
    Expect(failed.Length == 3 && !File.Exists(first), "A failed build retained a previous assembly or lost a row");
    foreach (var row in failed) ExpectBuildFailure(row, "Shared build failed");
    Console.WriteLine("PASS shared project outputs verify independently in either order");
}

void CheckProjectGate()
{
    var library = Directory.CreateDirectory(Path.Combine(directory, "Direct library")).FullName;
    File.WriteAllText(Path.Combine(library, "Directory.Build.props"), "<Project />");
    var project = Path.Combine(library, "Library.csproj");
    var source = Path.Combine(library, "Methods.cs");
    const string projectText = """
        <Project Sdk="Microsoft.NET.Sdk">
          <PropertyGroup>
            <TargetFramework>net11.0</TargetFramework>
            <AssemblyName Condition="'$(Configuration)' == 'Release'">Direct.Custom</AssemblyName>
          </PropertyGroup>
        </Project>
        """;
    File.WriteAllText(project, projectText);
    const string implementation = """
        public static class Methods
        {
            public static ulong First(ulong left, ulong right) => unchecked(left + right);
            public static ulong Second(ulong left, ulong right) => unchecked(left - right);
            public static ulong Unsupported(ulong left, ulong right)
            {
                System.Console.WriteLine(left);
                return left + right;
            }
        }
        """;
    File.WriteAllText(source, implementation);
    Run(["dotnet", "build", project, "-c", "Release"]);
    var ordinary = Path.Combine(library, "bin", "Release", "net11.0", "Direct.Custom.dll");
    var original = Sha(ordinary);
    var proof = Path.Combine(package, "First.lean");
    const string theorem = "First.correctness";
    const string method = "Methods::First(ulong,ulong)";
    string[] Options(string selected, string signature = method) =>
        ["--method", signature, "--proof", proof, "--theorem", selected, "--format", "json"];
    JsonElement Direct(int exit, string selected = theorem, string signature = method, string? framework = null)
    {
        string[] target = framework is null ? [] : ["--framework", framework];
        var result = Execute([.. cli, "gates", project, .. target, .. Options(selected, signature)]);
        Expect(result.Code == exit, "Unexpected direct gate exit:\n" + result.Output);
        var report = JsonSerializer.Deserialize<JsonElement>(result.Stdout);
        Expect(report.GetProperty("failed").GetInt32() == exit, "Unexpected failure count", report);
        return report.GetProperty("variants").EnumerateArray().Single();
    }
    var passed = Direct(0);
    var output = Text(passed, "output")!;
    var certificate = Path.Combine(output, "verified.json");
    var verified = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(certificate));
    Expect(Text(passed, "status") == "verified" && Text(passed, "outcome") == "verified" &&
        Text(passed, "build") == "built" &&
        Text(passed, "extraction") == "extracted" && Text(verified, "theorem") == theorem &&
        Path.GetFileName(Assembly(passed)) == Path.GetFileName(ordinary) && Assembly(passed) != ordinary &&
        File.Exists(Path.Combine(output, "identity.json")), "Direct gate did not verify the Release build", passed);

    var analyzer = At("SourceDiagnostics/bin/Nethermind.LeanCIL.SourceDiagnostics.dll");
    var targets = Path.Combine(library, "LeanCIL.methods.txt");
    var boxed = implementation.Replace("unchecked(left + right)", "unchecked((ulong)(object)left + right)");
    Expect(boxed != implementation, "The fixture did not add boxing to Methods.First");
    Run(["dotnet", "build", At("SourceDiagnostics"), "-c", "Release"]);
    File.WriteAllText(targets, "M:Methods.First(System.UInt64,System.UInt64)");
    string WithDiagnostics(string xml, string folder, string dll) => xml.Replace("</Project>", $"""
          <PropertyGroup>
            <WarningsAsErrors>$(WarningsAsErrors);LCIL0001;CS8034;AD0001</WarningsAsErrors>
          </PropertyGroup>
          <ItemGroup>
            <Analyzer Include="{Path.GetRelativePath(folder, dll)}" />
            <AdditionalFiles Include="{Path.GetRelativePath(folder, targets)}" />
          </ItemGroup>
        </Project>
        """);

    void CheckSourceDiagnostics()
    {
        var broken = Path.Combine(directory, "BrokenAnalyzer.dll");
        File.WriteAllText(project, WithDiagnostics(projectText, library, broken));
        BuildFailure("error CS0006");
        File.WriteAllText(broken, "Invalid analyzer assembly");
        BuildFailure("error CS8034");
        File.WriteAllText(project, WithDiagnostics(projectText, library, analyzer));
        File.WriteAllText(source, boxed);
        BuildFailure("error LCIL0001");
        File.WriteAllText(source, implementation);
        var analyzed = Direct(0);
        var report = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(certificate));
        Expect(Text(analyzed, "status") == "verified" && Text(report, "theorem") == theorem &&
            Text(report, "identitySha256") == Text(verified, "identitySha256") && Sha(ordinary) == original,
            "The analyzer changed the certified extraction or ordinary build", analyzed);
        File.WriteAllText(project, projectText);
        Console.WriteLine("PASS project builds enforce source diagnostics and preserve the verified extraction");
    }
    CheckSourceDiagnostics();
    CheckDeclaredProofs();
    var failed = Direct(1, "First.absent");
    Expect(Text(failed, "status") == "failed" && Text(failed, "build") == "built" &&
        Text(failed, "extraction") == "extracted" && !File.Exists(certificate),
        "Missing theorem kept a certificate", failed);
    File.WriteAllText(certificate, verified.GetRawText());
    var absent = Direct(1, signature: "Methods::Absent(ulong,ulong)");
    Expect(Text(absent, "stage") == "extraction" && Text(absent, "outcome") == "error" &&
        Text(absent, "build") == "built" &&
        !File.Exists(certificate), "Missing method kept a certificate", absent);
    const string unsupportedMethod = "Methods::Unsupported(ulong,ulong)";
    var unsupported = Direct(1, signature: unsupportedMethod);
    var rejection = unsupported.GetProperty("failure");
    Expect(Text(unsupported, "status") == "failed" && Text(unsupported, "outcome") == "unsupported" &&
        Text(rejection, "kind") == "unsupported-extraction" &&
        rejection.GetProperty("method").ValueKind == JsonValueKind.Null &&
        rejection.GetProperty("rerun")[3].GetString() == unsupportedMethod && !File.Exists(certificate),
        "Unsupported CIL was confused with a missing selector or attributed to a stale identity", unsupported);

    void BuildFailure(string diagnostic, string? framework = null)
    {
        File.WriteAllText(certificate, verified.GetRawText());
        var failure = Path.Combine(output, "failed.json");
        File.WriteAllText(failure, "{}");
        var row = Direct(1, framework: framework);
        Expect(Text(row, "stage") == "build" && Text(row, "build") == "failed" && Text(row, "outcome") == "error" &&
            Text(row, "error")!.Contains(diagnostic, StringComparison.Ordinal) &&
            !File.Exists(certificate) && !File.Exists(failure),
            "Project failure retained an earlier result or lacked its diagnostic", row);
    }
    var timestamp = File.GetLastWriteTimeUtc(source);
    File.WriteAllText(certificate, verified.GetRawText());
    File.WriteAllText(source, implementation.Replace("left + right", "left - right"));
    File.SetLastWriteTimeUtc(source, timestamp);
    var wrong = Direct(1);
    Expect(Text(wrong, "stage") == "proof checking" && Text(wrong, "outcome") == "unproved" &&
        Text(wrong, "extraction") == "extracted" &&
        !File.Exists(certificate), "Changed implementation kept a certificate", wrong);
    File.AppendAllText(source, "\n#error Invalid implementation\n");
    File.SetLastWriteTimeUtc(source, timestamp);
    BuildFailure("Invalid implementation");
    File.WriteAllText(source, implementation);
    File.WriteAllText(project, "<Project");
    BuildFailure("could not evaluate");
    File.WriteAllText(project, projectText.Replace("net11.0", "net10.0"));
    BuildFailure("net11.0");
    BuildFailure("does not declare", "net11.0");
    File.WriteAllText(project, "<Project />");
    BuildFailure("SDK-style");
    File.WriteAllText(project, projectText.Replace("</Project>",
        """<ItemGroup><ProjectReference Include="Other.csproj" /></ItemGroup></Project>"""));
    BuildFailure("ProjectReference");
    Expect(Sha(ordinary) == original, "A direct project gate changed the ordinary build");
    File.WriteAllText(project, projectText);
    Run(["dotnet", "build", project, "-c", "Release", "--no-incremental"]);
    Expect(Sha(ordinary) == original, "The ordinary build picked up generated project sources");

    static string MultiTargetProject() =>
        """
            <Project Sdk="Microsoft.NET.Sdk">
              <PropertyGroup>
                <TargetFrameworks>net10.0</TargetFrameworks>
                <TargetFrameworks Condition="'$(Configuration)' == 'Release'">net10.0;net11.0</TargetFrameworks>
                <AssemblyName Condition="'$(TargetFramework)' == 'net11.0'">Selected.Target</AssemblyName>
              </PropertyGroup>
              <ItemGroup Condition="'$(TargetFramework)' == 'net10.0'">
                <ProjectReference Include="Missing.csproj" />
              </ItemGroup>
              <Target Name="OtherFramework" BeforeTargets="CollectPackageReferences;CoreCompile"
                      Condition="'$(TargetFramework)' == 'net10.0'">
                <Error Text="Restored or built the unselected target" />
              </Target>
              <Target Name="CheckDeclaration" BeforeTargets="CoreCompile"
                      Condition="'$(TargetFrameworks)' != 'net10.0;net11.0'">
                <Error Text="Changed the project's declared framework list" />
              </Target>
            </Project>
            """;

    void CheckFrameworkSelection()
    {
        const string target = "net11.0";
        var single = Direct(0, framework: target);
        Expect(Text(single, "status") == "verified", "Explicit single framework failed", single);
        foreach (var empty in new[] { "", "   " })
            Invalid(project, "requires a target framework name", [.. Options(theorem), "--framework", empty]);
        Expect(File.Exists(certificate), "A blank framework option cleared the previous run");
        File.WriteAllText(project, projectText.Replace("net11.0", "net10.0;net11.0"));
        BuildFailure("Use TargetFrameworks", target);
        File.WriteAllText(project, projectText.Replace("</PropertyGroup>",
            "<TargetFrameworks>net10.0;net11.0</TargetFrameworks></PropertyGroup>"));
        BuildFailure("either TargetFramework or TargetFrameworks", target);
        var multi = MultiTargetProject();
        File.WriteAllText(project, multi);
        File.WriteAllText(source, implementation + "\n#if NET10_0\n#error Unselected framework\n#endif\n");
        BuildFailure("--framework net11.0");
        BuildFailure("does not declare", "net9.0");
        BuildFailure("supports only net11.0", "net10.0");
        var chosen = Direct(0, framework: target);
        Expect(Text(chosen, "status") == "verified" && Path.GetFileName(Assembly(chosen)) == "Selected.Target.dll" &&
            File.Exists(certificate) && Sha(ordinary) == original, "Wrong or unisolated target build", chosen);

        File.WriteAllText(project, multi.Replace("ItemGroup Condition=\"'$(TargetFramework)' == 'net10.0'",
            "ItemGroup Condition=\"'$(TargetFramework)' == 'net11.0'"));
        BuildFailure("ProjectReference", target);
        File.WriteAllText(project, "<Project");
        BuildFailure("could not evaluate", target);
        File.WriteAllText(project, multi);
        File.AppendAllText(source, "\n#error Selected implementation fails\n");
        BuildFailure("Selected implementation fails", target);
        File.WriteAllText(source, implementation);
        File.WriteAllText(project, projectText);
        Expect(Sha(ordinary) == original, "Framework selection changed the ordinary Release build");
        Console.WriteLine("PASS direct framework selection restores and builds only the chosen inner project");
    }
    CheckFrameworkSelection();

    void Invalid(string path, string diagnostic, params string[] options)
    {
        var result = Execute([.. cli, "gates", path, .. options]);
        Expect(result.Code != 0 && result.Output.Contains(diagnostic, StringComparison.Ordinal),
            "Missing option diagnostic " + diagnostic + ":\n" + result.Output);
    }

    void CheckDeclaredProofs()
    {
        const string first = """
            <LeanCILProof Include="Package/First.lean" Name="first"
                          Method="Methods::First(ulong,ulong)" Theorem="First.correctness" />
            """;
        const string second = """
            <LeanCILProof Include="Package/Second.lean" Name="second"
                          Method="Methods::Second(ulong,ulong)" Theorem="Second.correctness" />
            """;
        var declared = Path.Combine(directory, "Declared.csproj");
        string Declare(string xml) => xml.Replace("</PropertyGroup>", """
              <EnableDefaultCompileItems>false</EnableDefaultCompileItems>
            </PropertyGroup>
            """).Replace("</Project>", $"""
              <ItemGroup>
                <Compile Include="Direct library/Methods.cs" />
                {first}
                {second}
              </ItemGroup>
            </Project>
            """);
        var text = Declare(projectText);
        void Reject(string xml, string diagnostic = "LeanCILProof")
        {
            File.WriteAllText(declared, xml);
            Invalid(declared, diagnostic, "--only", "first", "--plan", "2");
        }
        Reject(projectText);
        Reject(text.Replace("<ItemGroup>", """<ItemGroup Condition="false">"""));
        Reject(text.Replace(second, second.Replace("Include=", """Condition="false" Include=""")));
        Reject(text.Replace(second, $"</ItemGroup><Target Name=\"Dynamic\"><ItemGroup>{second}</ItemGroup></Target>" +
            "<ItemGroup>"));
        Reject(text.Replace(second, second.Replace("Include=", "Update=")));
        Reject(text.Replace(second, second.Replace("Theorem=", "Unsupported=")));
        Reject(text.Replace(second, second.Replace("Second.correctness", "$(Theorem)")));
        Reject(text.Replace(second, second.Replace("Name=\"second\"", "Name=\"FIRST\"")), "duplicate gate");
        foreach (var invalid in new[] { "../First.lean", "Package\\First.lean", "Package/*.lean",
            "Package/First.lean;Package/Second.lean", "Package/%2E%2E/First.lean", "Package/Absent.lean" })
            Reject(text.Replace("Package/Second.lean", invalid));
        var nested = Directory.CreateDirectory(Path.Combine(directory, "Other package")).FullName;
        File.WriteAllText(Path.Combine(nested, "lakefile.toml"), "name = \"other\"");
        File.Copy(proof, Path.Combine(nested, "Second.lean"));
        Reject(text.Replace("Package/Second.lean", "Other package/Second.lean"), "one Lake package");

        File.WriteAllText(declared, WithDiagnostics(text, directory, analyzer));
        File.WriteAllText(source, boxed);
        Invalid(declared, "error LCIL0001", "--only", "first", "--format", "json");
        File.WriteAllText(source, implementation);
        var analyzed = JsonSerializer.Deserialize<JsonElement>(Run([.. cli, "gates", declared,
            "--only", "first", "--format", "json"]));
        Expect(analyzed.GetProperty("passed").GetInt32() == 1, "Expected the first proof with diagnostics", analyzed);

        File.WriteAllText(declared, text);
        var full = JsonSerializer.Deserialize<JsonElement>(Run([.. cli, "gates", declared, "--plan", "2",
            "--format", "json"]));
        Expect(full.GetProperty("groups").GetArrayLength() == 2, "Expected both project proofs", full);
        ExpectChangedPlan(declared, At("global.json"), "first/scalar/production", "second/scalar/production");
        var plans = Path.Combine(directory, "plans");
        var downloads = Path.Combine(directory, "downloads");
        var merged = Path.Combine(directory, "merged");
        var summary = Path.Combine(directory, "summary.md");
        var jobs = new ConsumerJobs(ExtractorPath, Root, plans, Run(["git", "rev-parse", "HEAD"]).Trim());
        var projectPlan = Path.Combine(plans, "1.json");
        JsonElement CheckWorkflow(string xml, string framework = "")
        {
            File.WriteAllText(declared, xml);
            var matrix = jobs.Plan(Path.GetRelativePath(Root, declared), "", 2, "", "", false,
                changed: [Path.GetRelativePath(Root, Path.Combine(package, "FirstSupport.lean"))],
                framework: framework);
            File.WriteAllText(declared, xml.ReplaceLineEndings("\n"));
            Expect(jobs.Run(matrix.Single(), downloads, "", "", "", false) == 0, "Project shard failed");
            Expect(jobs.Require(downloads, "shard-", merged, summary, "success") == 0,
                "The workflow did not accept the project results");
            var report = File.ReadAllText(Path.Combine(downloads, "results.json"));
            var row = JsonSerializer.Deserialize<JsonElement>(report).GetProperty("rows").EnumerateArray().Single();
            Expect(Text(row, "id") == "first/scalar/production" && Text(row, "status") == "verified",
                "Changed support selected the wrong project proof", row);
            return row;
        }
        CheckWorkflow(text);
        var single = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(projectPlan));
        Expect(!single.GetProperty("selection").TryGetProperty("framework", out _) &&
            Text(single, "manifest") == Text(full, "manifest"), "The workflow added a target to an implicit plan");
        Invalid(declared, "differs from the project's saved plan",
            "--framework", "net11.0", "--plan-group", projectPlan, "job-1");
        File.WriteAllText(declared, text.Replace("First.correctness", "First.other"));
        Invalid(declared, "plan was made for", "--plan-group", projectPlan, "job-1");

        var multi = Declare(MultiTargetProject());
        File.WriteAllText(declared, multi);
        Invalid(declared, "--framework net11.0", "--only", "second");
        Invalid(declared, "requires a target framework name", "--framework", "   ", "--plan", "2");
        Invalid(declared, "supports only net11.0", "--framework", "net10.0", "--plan", "2");
        Invalid(declared, "--require-results needs --plan", "--require-results", downloads);
        var chosen = JsonSerializer.Deserialize<JsonElement>(Run([.. cli, "gates", declared,
            "--framework", "NET11.0", "--only", "second", "--plan", "2", "--format", "json"]));
        Expect(Text(chosen.GetProperty("selection"), "framework") == "net11.0" &&
            chosen.GetProperty("selected").EnumerateArray().Single().GetString() == "second/scalar/production",
            "Framework selection lost the declared second proof", chosen);
        var selected = CheckWorkflow(multi, framework: " net11.0 ");
        Expect(Path.GetFileName(Assembly(selected)) == "Selected.Target.dll",
            "The workflow built the wrong project target", selected);
        Invalid(declared, "supports only net11.0", "--framework", "net10.0", "--plan-group", projectPlan, "job-1");
        Run([.. cli, "gates", declared, "--framework", "NET11.0", "--require-results", downloads,
            "--plan", projectPlan]);
        var planned = JsonNode.Parse(File.ReadAllText(projectPlan))!;
        Expect(planned["manifest"]!.GetValue<string>() == Text(chosen, "manifest"),
            "Framework case changed the project digest");
        Expect(planned["selection"]!.AsObject().Remove("framework"), "Workflow plan omitted the explicit framework");
        File.WriteAllText(projectPlan, planned.ToJsonString());
        Invalid(declared, "plan was made for", "--plan-group", projectPlan, "job-1");
        Invalid(declared, "plan was made for", "--require-results", downloads, "--plan", projectPlan);
        var combined = jobs.Plan(Path.GetRelativePath(Root, declared), "Examples/Gates/leancil.gates.json",
            1, "", "", false, framework: "net11.0");
        Expect(combined is [{ catalog: 1 }, { catalog: 2 }], "The target also applied to the JSON catalog");
        File.Delete(declared);
        Console.WriteLine("PASS project proof discovery, workflow selection, verification and collection");
    }
    Invalid(project, "--theorem", "--method", method, "--proof", proof);
    Invalid(project, "--method", "--theorem", theorem, "--proof", proof);
    Invalid(project, "--proof", "--method", method, "--theorem", theorem);
    foreach (var invalid in new[] { Path.GetPathRoot(proof)!, Path.Combine(package, "a"), project, package })
        Invalid(project, ".lean source", "--method", method, "--proof", invalid, "--theorem", theorem);
    Invalid(project, "Lake package", "--method", method, "--proof",
        Path.Combine(Path.GetPathRoot(proof)!, "AbsentPackage", "First.lean"), "--theorem", theorem);
    Invalid(project, "duplicate option", [.. Options(theorem), "--proof", proof]);
    Invalid(project, "duplicate option", [.. Options(theorem), "--theorem", theorem]);
    Invalid(project, "duplicate option", [.. Options(theorem), "--framework", "net11.0", "--framework", "net11.0"]);
    Invalid(project, "Missing value", [.. Options(theorem), "--framework"]);
    Invalid(manifest, ".csproj", "--framework", "net11.0");
    Invalid(project, "manifest", [.. Options(theorem), "--plan", "2"]);
    Invalid(manifest, ".csproj", "--proof", proof);
    var missing = Path.Combine(library, "absent");
    Invalid(Path.Combine(missing, "Library.csproj"), "Project not found", Options(theorem));
    Expect(!Directory.Exists(missing), "A mistyped project created its parent directory");
    File.WriteAllText(certificate, verified.GetRawText());
    File.Delete(project);
    Invalid(project, "Project not found", Options(theorem));
    Expect(!File.Exists(certificate), "The missing project kept its earlier certificate");
    Console.WriteLine("PASS direct project gate isolates the build and clears stale certificates on failure");
}

CheckProjectOutputs();
CheckProjectGate();
if (args is ["--project-only"]) return;
Manifest(controls: false);
var bindings = Path.Combine(package, "Bindings");
Expect(!Directory.Exists(bindings), "A catalog's sources existed before the first run");
var all = Gates(0);
Expect(all.Length == 18 && all.Count(row => Text(row, "status") == "rejected") == 3,
    "Expected three methods, three profiles, every variant and the catalog's gates from one manifest");
Expect(all.Where(row => Text(row, "gate")!.StartsWith("third-", StringComparison.Ordinal))
    .Select(row => Text(row, "id")).Order().SequenceEqual(["third-scalar/scalar/production",
        "third-x64-v3/x64-v3/production"]) && File.Exists(Path.Combine(bindings, "ThirdVector.lean")),
    "The catalog's gates were not generated and verified with the manifest's");
string[] programmed = ["baseline", "reordered", "wrong-xor", "wrong-sub", "unchanged-reordered"];
foreach (var row in all)
{
    var variant = Text(row, "variant")!;
    var rejected = variant.StartsWith("wrong-", StringComparison.Ordinal);
    // The kernel accepts reordered structurally and definitional only by unfolding Definitional.entry.
    var statement = variant is "production" or "unchanged-reordered" ? null
        : variant == "witness-accepted" ? "independent" : "same";
    var status = rejected ? "rejected" : variant == "unchanged-reordered" ? "unchanged" : "verified";
    if (status == "unchanged" || statement == "independent")
        Expect(!row.TryGetProperty("candidate", out _), "No shared contract was checked", row);
    else CheckCandidate(row);
    var hasImports = row.TryGetProperty("importAssurance", out var imports);
    Expect(status == "verified"
            ? hasImports && imports.GetProperty("published").GetArrayLength() == 0 &&
                imports.GetProperty("assumed").GetArrayLength() == 0 &&
                !imports.GetProperty("locallyComposed").GetBoolean()
            : !hasImports,
        "Only a proved variant can report that it has no contract imports", row);
    Expect(Text(row, "status") == status && Text(row, "outcome") == (rejected ? "refuted" : status) &&
        Text(row, "build") == (Text(row, "gate") == "first" ? "built" : null) &&
        Text(row, "extraction") == "extracted" &&
        Text(row, "program") == (programmed.Contains(variant) ? "passed" : null) &&
        (rejected ? row.GetProperty("refutation").GetProperty("status").GetString() == "verified"
            : row.GetProperty("refutation").ValueKind == JsonValueKind.Null) &&
        StatementStatus(row) == statement,
        "A variant did not report its build, extraction, program, refutation, proof and statement outcomes", row);
}
var requestedOutputs = File.ReadAllText(Path.Combine(outputs, "requests.json"));
Expect(!requestedOutputs.Contains(JsonSerializer.Serialize(Text(Row(all, "unchanged-reordered"), "output"))),
    "An unchanged variant requested a proof");
var templated = File.ReadAllText(Path.Combine(package, "Generated", "first", "scalar", "templated", "Proof.lean"));
Expect(templated.Contains("(left + right)") &&
    templated.Contains("-- Generated from\n-- the correctness template (correctness).!") &&
    !templated.Contains("replaced") && !templated.Contains('@'),
    "A named template did not merge and recursively expand values over its own:\n" + templated);
Expect(!all.Any(row => Text(row, "variant") == "wrong-sub" && Text(row, "profile") == "x64-v3"),
    "A variant restricted to one profile ran under another");
NoRejectedCertificates(all);
Expect(Directory.GetDirectories(Path.Combine(outputs, "builds")).Length == 4 &&
    Assembly(Row(all, "production")) == Assembly(Row(all, "baseline", "x64-v3")),
    "Production and baseline, with the same project and properties, did not share one build");
CheckExpectedContract(Assembly(Row(all, "production")), Assembly(Row(all, "reordered")));
foreach (var (variant, profile, witness) in
    new[] { ("wrong-xor", "x64-v3", "WrongXor"), ("wrong-sub", "scalar", "WrongSub") })
{
    var generated = File.ReadAllText(Path.Combine(package, "Generated", "first", profile, variant, "Refutation.lean"));
    Expect(!generated.Contains('@') && !generated.Contains('\r') &&
        generated.Contains($"(input := ({witnesses[witness].Left}, {witnesses[witness].Right}))"),
        "A template was not instantiated with its witness: " + variant);
}

CheckConfigurationSelection(Assembly(Row(all, "production")));

var proofChanged = Gates(0, "--changed", Path.Combine(package, "FirstSupport.lean"), "--profile", "scalar");
Expect(proofChanged.Length == 7 && proofChanged.All(row => Text(row, "gate") == "first"),
    "Proof closure selection included the unrelated second method");
var sourceChanged = Gates(0, "--changed", Path.Combine(second, "Second.cs"));
Expect(sourceChanged.Length == 3 && sourceChanged.All(row => Text(row, "theorem") == "Second.correctness"),
    "Method source selection did not follow the extracted method metadata");
var spareChanged = Execute([.. cli, "gates", manifest, "--changed", Path.Combine(second, "Spare.cs")]);
Expect(spareChanged.Code != 0 &&
    spareChanged.Output.Contains("No gates depend on the changed paths.", StringComparison.Ordinal),
    "A source no extracted method reaches selected its assembly's gates");
var constantChanged = Gates(0, "--changed", Path.Combine(second, "Switches.cs"));
Expect(constantChanged.Count(row => Text(row, "theorem") == "Second.correctness") == 3 &&
    constantChanged.All(row => Assembly(row) == Assembly(sourceChanged[0])),
    "A changed constant did not select exactly the gates of the assembly beside its source");
var defaults = Path.Combine(second, "Defaults.cs");
var builtDefaults = File.ReadAllText(defaults);
// A default can follow punctuation or be supplied entirely by an attribute.
foreach (var parameter in new[] { "[Description(\"n\")] int n = 3", "int n /* units */ = 4",
    "[Description(\"a;b\")] int n = 4",
    "[System.Runtime.InteropServices.Optional, System.Runtime.InteropServices.DefaultParameterValue(4)] int n",
    "[System.Runtime.InteropServices.Optional, System.Runtime.InteropServices.DefaultParameterValueAttribute(4)] int n"
})
{
    File.WriteAllText(defaults, builtDefaults.Replace("[Description(\"n\")] int n = 3", parameter,
        StringComparison.Ordinal));
    var defaultChanged = Gates(0, "--changed", defaults);
    Expect(defaultChanged.Count(row => Text(row, "theorem") == "Second.correctness") == 3 &&
        defaultChanged.All(row => Assembly(row) == Assembly(sourceChanged[0])),
        $"A changed optional default `{parameter}` declared apart from its implementation did not select the " +
        "gates beside its source");
}
File.WriteAllText(defaults, builtDefaults);
var unbuilt = Path.Combine(directory, "Unbuilt", "Switches.cs");
Directory.CreateDirectory(Path.GetDirectoryName(unbuilt)!);
File.Copy(Path.Combine(second, "Switches.cs"), unbuilt);
var unbuiltChanged = Execute([.. cli, "gates", manifest, "--changed", unbuilt]);
Expect(unbuiltChanged.Code != 0 &&
    unbuiltChanged.Output.Contains("No gates depend on the changed paths.", StringComparison.Ordinal),
    "A changed constant no gate's assembly was compiled from selected gates");
var templateChanged = Gates(0, "--changed", template, "--profile", "scalar");
Expect(templateChanged.Select(row => Text(row, "variant")).Order().SequenceEqual(["wrong-sub", "wrong-xor"]),
    "A changed template did not select exactly the variants instantiated from it");
var fixtureChanged = Gates(0, "--changed", Path.Combine(fixture, "First.cs"), "--profile", "scalar");
Expect(fixtureChanged.Length == 9 && fixtureChanged.All(row => Text(row, "gate") == "first"),
    "A changed fixture source did not select exactly the variants built from its project");
var filtered = Gates(0, "--method", "Second", "--profile", "scalar", "--check");
Expect(filtered.Length == 1 && Text(filtered[0], "status") == "checked" && Text(filtered[0], "outcome") == "checked" &&
    !File.Exists(Path.Combine(Text(filtered[0], "output")!, "verified.json")),
    "Catalog filters or compile-only results were incorrect");
// Results and --profile use a named profile's name, and extraction reads its file.
var named = Gates(0, "--method", "Second", "--profile", "plain", "--check");
var namedIdentity = JsonDocument.Parse(File.ReadAllText(Path.Combine(Text(named.Single(), "output")!, "identity.json")))
    .RootElement.EnumerateObject().Single(property => property.Name == "profile").Value;
Expect(!named.Single().TryGetProperty("importAssurance", out _) &&
    Text(named.Single(), "profile") == "plain" && namedIdentity.EnumerateObject().Any(property =>
        property.Name.Equals("name", StringComparison.OrdinalIgnoreCase) && property.Value.GetString() == "plain-file"),
    "A named profile did not extract with its file", named.Single());
var json = Execute([.. cli, "gates", manifest, "--method", "Second", "--profile", "scalar", "--check",
    "--format", "json"]);
var document = JsonDocument.Parse(json.Stdout).RootElement;
Expect(json.Code == 0 && document.GetProperty("failed").GetInt32() == 0 &&
    document.GetProperty("variants").EnumerateArray().Single().GetProperty("status").GetString() == "checked",
    "The JSON report did not hold one document with the variant results:\n" + json.Output);
var checkRejected = Execute([.. cli, "gates", manifest, "--method", "First", "--profile", "scalar", "--check"]);
Expect(checkRejected.Code != 0 && checkRejected.Output.Contains("--check cannot evaluate", StringComparison.Ordinal),
    "--check accepted a rejection expectation");
// Plan both profiles with an addition in place of the product after testing source selection.
var secondAssembly = Path.Combine(second, "output", "Second.dll");
Mutate(secondAssembly, "Thirds", "Third", "wrong-product", product => product.Body.Instructions
    .Single(instruction => instruction.OpCode == OpCodes.Mul).OpCode = OpCodes.Add);
File.WriteAllText(Path.Combine(package, "ThirdRefutation.lean.in"),
    Witness("ThirdWitness", "ThirdWitness.contract.Refuted Extracted.program 0", "", "*"));
var thirdPath = Path.Combine(package, "Third.json");
var third = JsonNode.Parse(File.ReadAllText(thirdPath))!;
third["families"]![0]!["gate"]!["variants"] = JsonSerializer.SerializeToNode(new[]
{
    new { name = "wrong-product", assembly = "Variants/wrong-product/Second.dll", expect = "rejected",
        program = "different", refutation = new { template = "ThirdRefutation.lean.in",
            theorem = "ThirdWitness.refuted",
            values = new Dictionary<string, string> { ["LEFT"] = "1", ["RIGHT"] = "1" } } }
});
File.WriteAllText(thirdPath, third.ToJsonString());
var plan = Execute([.. cli, "gates", manifest, "--plan", "2", "--method", "Third", "--format", "json"]);
Expect(plan.Code == 0, "Planning the catalog's gates failed:\n" + plan.Output);
var planPath = Path.Combine(directory, "plan.json");
File.WriteAllText(planPath, plan.Stdout);
var jobs = Path.Combine(directory, "Jobs");
var thirdRows = new List<JsonElement>();
foreach (var job in new[] { "job-1", "job-2" })
{
    var jobResults = Path.Combine(jobs, job, "results.json");
    var run = Execute([.. cli, "gates", manifest, "--plan-group", planPath, job, "--results", jobResults]);
    Expect(run.Code == 0, "A planned group failed:\n" + run.Output);
    thirdRows.AddRange(JsonDocument.Parse(File.ReadAllText(jobResults)).RootElement.GetProperty("rows")
        .EnumerateArray());
}
foreach (var profile in new[] { "scalar", "x64-v3" })
    ExpectRefuted(thirdRows, "third-" + profile, profile, "wrong-product");
NoRejectedCertificates(thirdRows);
var required = Execute([.. cli, "gates", manifest, "--require-results", jobs, "--plan", planPath]);
Expect(required.Code == 0 && required.Output.Contains("all 4 planned rows passed"),
    "The results of every planned group did not satisfy the plan:\n" + required.Output);
Console.WriteLine("PASS project builds, per-variant proofs and profiles, witness refutations, catalogs and selection");

Manifest(controls: true);
var controls = Gates(1, "--method", "First", "--profile", "scalar");
foreach (var variant in new[] { "production", "baseline", "reordered", "wrong-xor", "wrong-sub", "definitional",
    "templated", "witness-accepted", "unchanged-reordered" })
    Expect(Text(Row(controls, variant), "status") != "failed", "A failing control failed another variant: " + variant,
        Row(controls, variant));
var requested = JsonDocument.Parse(File.ReadAllText(Path.Combine(outputs, "requests.json"))).RootElement
    .GetProperty("requests").EnumerateArray().Select(request => request.GetProperty("output").GetString()).ToHashSet();
void Failed(string variant, string message, Func<JsonElement, bool> leg, string gate = "first")
{
    var row = Row(controls, variant, gate: gate);
    Expect(!row.TryGetProperty("candidate", out _), "A failed candidate retained comparison evidence", row);
    Expect(Text(row, "status") == "failed" && Text(row, "outcome") == "error" && leg(row), message, row);
}
Failed("refutation-fails", "A refutation that does not verify passed or was misreported", row =>
    Text(row, "error") is null && row.GetProperty("refutation").GetProperty("status").GetString() == "failed");
Failed("production-verifies", "A proof that verifies counted as a rejection", row =>
    Text(row, "error")!.Contains("but the proof checked", StringComparison.Ordinal) &&
    row.GetProperty("refutation").GetProperty("status").GetString() == "verified" &&
    StatementStatus(row) == "different");
// The refutation and the rejection both hold, so only the statement comparison fails these rows.
// A genuine counterexample to another contract verifies and still fails the gate at statement identity.
Failed("unrelated-refutation", "A refutation of another contract counted as a rejection", row =>
    Text(row, "stage") == "statement identity" && StatementStatus(row) == "different" &&
    row.GetProperty("refutation").GetProperty("status").GetString() == "verified" &&
    Text(row, "error")!.Contains("does not state the counterexample predicate", StringComparison.Ordinal) &&
    row.GetProperty("statement").GetProperty("variant").GetString()!.StartsWith("Unrelated.refuted : "));
Failed("weaker-statement", "A weaker own statement certified the variant", row =>
    Text(row, "stage") == "statement identity" && StatementStatus(row) == "different" &&
    !File.Exists(Path.Combine(Text(row, "output")!, "verified.json")));
foreach (var variant in new[] { "program-differs", "not-renamed" })
    Failed(variant, "A program comparison that does not hold passed or reached verification", row =>
        Text(row, "stage") == "program comparison" && Text(row, "program") == "failed" &&
        !requested.Contains(Text(row, "output")));
// The refutation is then the output's last checked request, so it must not leave its certificate.
Failed("missing-proof", "A missing proof counted as a rejection", row =>
    Text(row, "stage") == "proof selection" && Text(row, "error")!.Contains("not found", StringComparison.Ordinal) &&
    row.GetProperty("refutation").GetProperty("status").GetString() == "verified");
foreach (var variant in new[] { "missing-template", "unused-value", "cyclic-template" })
    Failed(variant, "A template that cannot be instantiated counted as a rejection", row =>
        Text(row, "stage") == "refutation template" && !requested.Contains(Text(row, "output")) &&
        !File.Exists(Path.Combine(package, "Generated", "first", "scalar", variant, "Refutation.lean")) &&
        (variant != "cyclic-template" ||
            Text(row, "error")!.Contains("Cyclic template placeholder reference", StringComparison.Ordinal)));
Failed("build-fails", "A failed build counted as a rejection", row =>
    Text(row, "stage") == "build" && Text(row, "build") == "failed");
Failed("extraction-fails", "A failed extraction counted as a rejection", row =>
    Text(row, "stage") == "extraction" && Text(row, "build") == "built" && Text(row, "extraction") == "failed");
Failed("internal-error", "A proof that panics counted as a rejection", row =>
    Text(row, "error")!.Contains("Lean reported an internal error", StringComparison.Ordinal));
// A negated contract follows from a run the model does not cover, so the audit refuses it as a refutation.
Failed("negated-refutation", "A negated contract counted as a refutation", row =>
    row.GetProperty("refutation").GetProperty("status").GetString() == "failed" &&
    row.GetProperty("refutation").GetProperty("error").GetString()!.Contains(
        "which a run the model does not cover can prove", StringComparison.Ordinal));
// A statement of the run itself names no contract, so it has no counterexample predicate to refute.
var raw = Row(controls, "raw-rejected", gate: "raw-first");
Expect(Text(raw, "status") == "failed" && Text(raw, "stage") == "statement identity" &&
    Text(raw, "error")!.Contains("does not state a contract's Holds", StringComparison.Ordinal),
    "A rejected variant of a gate that states no contract passed or was misreported", raw);
// A theorem that verifies but states no contract's Holds of the entry method says nothing about the gate's method.
foreach (var (gate, expected) in new[]
{
    ("raw-first", "does not state a contract's Holds"), ("helper-first", "does not state a contract's Holds"),
    ("wrong-entry", "of method 1,")
})
    Failed("production", "A gate whose theorem is no Holds of its entry method passed or was misreported", row =>
        Text(row, "stage") == "statement identity" &&
        Text(row, "error")!.Contains(expected, StringComparison.Ordinal) &&
        !File.Exists(Path.Combine(Text(row, "output")!, "verified.json")), gate);
NoRejectedCertificates(controls);

var helperOnly = Gates(1, "--only", "helper-first/scalar/baseline").Single();
Expect(Text(helperOnly, "stage") == "statement identity" &&
    Text(helperOnly, "error")!.Contains("does not state a contract's Holds", StringComparison.Ordinal) &&
    !File.Exists(Path.Combine(Text(helperOnly, "output")!, "verified.json")),
    "Selecting only a variant accepted a matching helper theorem as the production claim", helperOnly);

// A profile the gate does not list is a manifest error, before anything is built.
File.WriteAllText(manifest, File.ReadAllText(manifest)
    .Replace("\"profiles\":[\"scalar\"]", "\"profiles\":[\"arm64\"]"));
var invalid = Execute([.. cli, "gates", manifest]);
Expect(invalid.Code != 0 && invalid.Output.Contains("lists a profile its gate does not", StringComparison.Ordinal),
    "A variant profile outside its gate's was accepted");
void Invalid(string message, string expected)
{
    var result = Execute([.. cli, "gates", manifest]);
    Expect(result.Code != 0 && result.Output.Contains(expected, StringComparison.Ordinal),
        message + ":\n" + result.Output);
}
Manifest(false, new { name = "loop-a", build = Build("Baseline"), expect = "unchanged", program = "same",
    programOf = "loop-b" }, new { name = "loop-b", build = Build("Baseline"), expect = "unchanged", program = "same",
    programOf = "loop-a" });
Invalid("A programOf cycle was accepted", "through a cycle: loop-a");
Manifest(false);
void Edit(string from, string to) => File.WriteAllText(manifest, File.ReadAllText(manifest).Replace(from, to));
Edit("\"programOf\":\"reordered\"", "\"programOf\":\"absent\"");
Invalid("An unknown programOf variant was accepted", "unknown variant or through a cycle: absent");
Manifest(false);
Edit("\"plain\":\"@plain.json\"", "\"scalar\":\"@plain.json\"");
Invalid("A named profile shadowed a built-in profile", "Profile scalar has the name of a built-in profile.");
Console.WriteLine("PASS build, extraction, program, template, proof and internal failures never count as rejections");

var examples = At("Examples/Assembly/bin/Examples.dll");
void Mutate(string source, string type, string method, string name, Action<MethodDefinition> mutate)
{
    var variant = Path.Combine(directory, "Variants", name);
    Directory.CreateDirectory(variant);
    using var module = ModuleDefinition.ReadModule(source);
    mutate(module.GetType(type).Methods.Single(candidate => candidate.Name == method));
    module.Write(Path.Combine(variant, Path.GetFileName(source)));
}
// An unchanged Second certifies, and an addition in place of its subtraction is refuted at a witness.
Mutate(secondAssembly, "Methods", "Second", "wrong-add", subtraction => subtraction.Body.Instructions
    .Single(instruction => instruction.OpCode == OpCodes.Sub).OpCode = OpCodes.Add);
File.WriteAllText(Path.Combine(package, "SecondRefutation.lean.in"),
    Witness("SecondWitness", "SecondWitness.contract.Refuted Extracted.program 0", "", "-"));
// A changed implementation flag exercises semantic comparison with an unchanged decoded program.
Mutate(examples, "Examples.Throws", "Percent", "no-inline", method =>
    method.ImplAttributes |= MethodImplAttributes.NoInlining);
Mutate(examples, "Examples.Throws", "Percent", "zero", method =>
{
    var result = method.Body.Instructions.Single(instruction => instruction.OpCode == OpCodes.Ret).Previous;
    if (result.OpCode != OpCodes.Ldarg_0) throw new InvalidOperationException("Expected Percent to return its input.");
    result.OpCode = OpCodes.Ldc_I4_0;
});
const string PercentContract = """
    /-- At the upper boundary Percent returns its argument without changing caller memory. -/
    def NAME.contract : MethodContract Unit where
      args _ := [.scalar (.i32 100)]
      pre _ _ := True
      footprint _ := []
      post _ initial final values := final = initial.enterActivation ∧ values = [.scalar (.i32 100)]
    """;
File.WriteAllText(Path.Combine(package, "Percent.lean"), $$"""
    import Extracted
    import CIL.Safety.MethodContract
    /-! A single bound caller on its last non-throwing input. -/
    open CIL.Safety
    {{PercentContract.Replace("NAME", "PercentGate", StringComparison.Ordinal)}}
    /-- The comparison includes the upper endpoint. -/
    theorem PercentGate.correctness : PercentGate.contract.Holds Extracted.program 0 := by
      intro input memory _
      exact MethodContract.Holds.intro (c := PercentGate.contract) (input := input)
        memory.enterActivation [.scalar (.i32 100)] ⟨16, rfl⟩ (Confined.enterActivation _ memory) ⟨rfl, rfl⟩
    #print axioms PercentGate.correctness

    """);
File.WriteAllText(Path.Combine(package, "PercentWitness.lean"), $$"""
    import Extracted
    import CIL.Safety.MethodContract
    /-! The changed Percent caller returns zero. -/
    open CIL.Safety
    {{PercentContract.Replace("NAME", "PercentWitness", StringComparison.Ordinal)}}
    /-- The observed zero at the endpoint violates the expected return. -/
    theorem PercentWitness.refuted : PercentWitness.contract.Refuted Extracted.program 0 :=
      .of_return (input := ()) (initial := Memory.empty) trivial
        (rfl : invoke Extracted.program 16 0 [.scalar (.i32 100)] Memory.empty = .ok _)
        (by rintro ⟨-, out, rfl, -, wrong⟩; revert wrong; decide)
    #print axioms PercentWitness.refuted

    """);
// Rent binds its exhausted throw to CoreLib rows, which program comparison and both proofs read. A changed message
// keeps the null-pool contract; a null-pool return refutes it.
void MutateRent(string name, Action<MethodDefinition> mutate) =>
    Mutate(examples, "Examples.ItemPool", "Rent", name, mutate);
MutateRent("message", rent => rent.Body.Instructions.Single(instruction => instruction.OpCode == OpCodes.Ldstr)
    .Operand = "Every item is rented.");
MutateRent("null-returns", rent =>
{
    var code = rent.Body.GetILProcessor();
    var first = rent.Body.Instructions[0];
    code.InsertBefore(first, Instruction.Create(OpCodes.Ldarg_0));
    code.InsertBefore(first, Instruction.Create(OpCodes.Brtrue, first));
    code.InsertBefore(first, Instruction.Create(OpCodes.Ldnull));
    code.InsertBefore(first, Instruction.Create(OpCodes.Ret));
});
const string NullPoolContract = """
    /-- Renting from a null pool raises `NullReferenceException` from any well-formed memory. -/
    def NAME.contract : OutcomeContract Unit where
      args _ := [.object .null]
      pre _ memory := memory.WellFormed
      footprint _ := []
      post _ _ _ _ := True
      raises _ _ := some (.runtime .nullReference)
    """;
File.WriteAllText(Path.Combine(package, "Rent.lean"), $$"""
    import Extracted
    import CIL.MethodIdentity
    import CIL.Safety.SymbolicExecution
    import CIL.Safety.HeapObjectFacts
    import CIL.Safety.ObjectFields
    import CIL.Safety.ClassCatalog
    import CIL.Safety.LoopScaffold
    import CIL.Safety.Forwarders
    import CIL.Safety.OutcomeContract
    /-! `ItemPool.Rent()` on a null pool, stated as an outcome contract. -/
    open CIL.Safety
    namespace RentGate
    bind_method rent rentBody := "Examples.PooledItem Examples.ItemPool::Rent()"
    bind_entry entry (memory : Memory) (pool : ManagedReference) (wellFormed : memory.WellFormed) :=
      rentBody with [.object pool] from memory allocating wellFormed
    end RentGate
    {{NullPoolContract.Replace("NAME", "RentGate", StringComparison.Ordinal)}}
    /-- The first field load faults on the null pool. -/
    theorem RentGate.correctness : RentGate.contract.Holds Extracted.program 0 := by
      intro _ memory wellFormed
      obtain ⟨home, entered, enter⟩ := RentGate.entry.checked memory .null wellFormed
      show Raises Extracted.program RentGate.rent [.object .null] memory (.runtime .nullReference)
      have ran : ∃ fuel, invoke Extracted.program fuel RentGate.rent [.object .null] memory =
          .error ⟨RentGate.rent, 1, .thrown .nullReference⟩ := by
        cil_checked_steps [enter.setup]
      obtain ⟨fuel, ran⟩ := ran
      exact ⟨fuel, _, ran, rfl⟩
    #print axioms RentGate.correctness

    """);
File.WriteAllText(Path.Combine(package, "RentWitness.lean"), $$"""
    import Extracted
    import CIL.Safety.OutcomeContract
    /-! A null pool that `ItemPool.Rent()` answers with null instead of raising. -/
    open CIL.Safety
    {{NullPoolContract.Replace("NAME", "RentWitness", StringComparison.Ordinal)}}
    /-- From empty memory the method returns null for a null pool instead of raising. -/
    theorem RentWitness.refuted : RentWitness.contract.Refuted Extracted.program 0 :=
      .of_return (input := ()) (initial := Memory.empty) Memory.empty_wellFormed
        (rfl : invoke Extracted.program 16 0 [.object .null] Memory.empty = .ok _) trivial
    #print axioms RentWitness.refuted

    """);
var variantManifest = Path.Combine(directory, "variants.json");
var variantResults = Path.Combine(directory, "variants-results.json");
string[] secondProfiles = ["scalar", "x64-v3", "plain"];
File.WriteAllText(variantManifest, JsonSerializer.Serialize(new
{
    schema = 1, proofRoot = "Package", outputRoot = "VariantOutputs", generatedRoot = "VariantGenerated",
    profiles = new Dictionary<string, string> { ["plain"] = "@plain.json" },
    gates = new object[] { new
    {
        name = "percent", assembly = examples, method = "Throws::Percent(uint)", profiles = scalar,
        proof = "Percent.lean", theorem = "PercentGate.correctness",
        variants = new object[]
        {
            new { name = "no-inline", assembly = "Variants/no-inline/Examples.dll", expect = "certifies",
                program = "same" },
            new { name = "zero", assembly = "Variants/zero/Examples.dll", expect = "rejected", program = "different",
                refutation = new { proof = "PercentWitness.lean", theorem = "PercentWitness.refuted" } }
        }
    }, new
    {
        name = "rent", assembly = examples, method = "ItemPool::Rent()", profiles = scalar, proof = "Rent.lean",
        theorem = "RentGate.correctness",
        variants = new object[]
        {
            new { name = "message", assembly = "Variants/message/Examples.dll", expect = "certifies",
                program = "different" },
            new { name = "null-returns", assembly = "Variants/null-returns/Examples.dll", expect = "rejected",
                program = "different",
                refutation = new { proof = "RentWitness.lean", theorem = "RentWitness.refuted" } }
        }
    }, new
    {
        name = "second", assembly = secondAssembly, method = "Methods::Second(ulong,ulong)", profiles = secondProfiles,
        proof = "Second.lean", theorem = "Second.correctness",
        variants = new object[]
        {
            new { name = "identical", assembly = secondAssembly, profiles = scalar, expect = "certifies",
                program = "same" },
            new { name = "wrong-add", assembly = "Variants/wrong-add/Second.dll", expect = "rejected",
                program = "different", refutation = new { template = "SecondRefutation.lean.in",
                    theorem = "SecondWitness.refuted",
                    values = new Dictionary<string, string> { ["LEFT"] = "0", ["RIGHT"] = "1" } } }
        }
    } }
}));
var variantRun = Execute([.. cli, "gates", variantManifest, "--results", variantResults]);
Expect(variantRun.Code == 0, "The Percent, Rent or Second gate failed:\n" + variantRun.Output);
var variantRows = JsonDocument.Parse(File.ReadAllText(variantResults)).RootElement.GetProperty("rows").EnumerateArray()
    .ToArray();
var (rentMessage, rentReturn) =
    (Row(variantRows, "message", gate: "rent"), Row(variantRows, "null-returns", gate: "rent"));
Expect(variantRows.Length == 13 && Text(Row(variantRows, "production", gate: "percent"), "status") == "verified" &&
    Text(Row(variantRows, "production", gate: "rent"), "status") == "verified",
    "The Percent, Rent or Second production proof did not verify:\n" + variantRun.Output);
var percentSame = Row(variantRows, "no-inline", gate: "percent");
var percentZero = Row(variantRows, "zero", gate: "percent");
Expect(Text(percentSame, "status") == "verified" && Text(percentSame, "program") == "passed" &&
    StatementStatus(percentSame) == "same", "An unchanged Percent did not certify", percentSame);
Expect(Text(percentZero, "status") == "rejected" && Text(percentZero, "program") == "passed" &&
    percentZero.GetProperty("refutation").GetProperty("status").GetString() == "verified" &&
    StatementStatus(percentZero) == "same", "A changed Percent return was not refuted", percentZero);
var secondSame = Row(variantRows, "identical", gate: "second");
Expect(Text(secondSame, "status") == "verified" && Text(secondSame, "program") == "passed" &&
    StatementStatus(secondSame) == "same", "An unchanged Second did not certify", secondSame);
foreach (var profile in secondProfiles) ExpectRefuted(variantRows, "second", profile, "wrong-add");
Expect(Text(rentMessage, "status") == "verified" && Text(rentMessage, "program") == "passed" &&
    StatementStatus(rentMessage) == "same", "A changed message did not certify bound Rent", rentMessage);
Expect(Text(rentReturn, "status") == "rejected" && Text(rentReturn, "program") == "passed" &&
    rentReturn.GetProperty("refutation").GetProperty("status").GetString() == "verified" &&
    StatementStatus(rentReturn) == "same", "A null-pool return was not refuted in the kernel", rentReturn);
NoRejectedCertificates(variantRows);
Console.WriteLine("PASS a single bound Percent certifies with unchanged CIL and refutes a changed return");
Console.WriteLine("PASS a bound Rent compares its CoreLib rows, certifies a new message and refutes a null return");
Console.WriteLine("PASS an unchanged Second certifies and an addition in place of its subtraction is refuted");

void ExpectRefuted(IEnumerable<JsonElement> rows, string gate, string profile, string variant)
{
    var production = Row(rows, "production", profile, gate);
    var mutant = Row(rows, variant, profile, gate);
    Expect(Text(production, "status") == "verified", "The production statement did not verify", production);
    Expect(Text(mutant, "status") == "rejected" && Text(mutant, "outcome") == "refuted" &&
        Text(mutant, "program") == "passed" &&
        mutant.GetProperty("refutation").GetProperty("status").GetString() == "verified" &&
        StatementStatus(mutant) == "same", "The mutant did not refute the production statement", mutant);
}

// A gate names contract imports as `extract` does, relative to the manifest; its caller verifies conditionally.
var importRoot = Path.Combine(directory, "Imports");
foreach (var project in new[] { "App", "Lib" })
{
    Directory.CreateDirectory(Path.Combine(importRoot, project));
    foreach (var file in Directory.EnumerateFiles(At("Tests/ContractImports/" + project)))
        File.Copy(file, Path.Combine(importRoot, project, Path.GetFileName(file)));
}
Run(["dotnet", "build", Path.Combine(importRoot, "App", "App.csproj"), "-c", "Release"]);
var importLibrary = Path.Combine(importRoot, "Lib", "bin", "ImportFixture.Lib.dll");
var importSidecar = Path.Combine(importRoot, "ImportFixture.Lib.leancil.contracts");
const string GateInterface = "GateImportContract";
var gateInterfaceSource = File.ReadAllText(At("Tests/ContractImports/ImportFixture.lean"));
string importClosure;
using (var interfaceVerification = new Program())
    importClosure = interfaceVerification.ContractClosureDigest(Path.Combine(importRoot, "interface-probe"),
        GateInterface, gateInterfaceSource, "ImportFixture.addOne");
var importContract = ImportFixtureContract(importLibrary, GateInterface, gateInterfaceSource, importClosure);
File.WriteAllText(importSidecar, importContract.ToJsonString());
File.Copy(At("Tests/ContractImports/Caller.lean"), Path.Combine(package, "ImportCaller.lean"));
var importManifest = Path.Combine(directory, "imports.json");
var importResults = Path.Combine(directory, "imports-results.json");
// The adjacent gate names a copy of the sidecar beside the library and resolves the library from it implicitly.
void ImportManifest(string implementationSha256, bool adjacentGate = false)
{
    var pins = new
    {
        importSha256 = new Dictionary<string, string> { ["ImportFixture.Lib"] = implementationSha256 },
        importInterfaceSha256 = new Dictionary<string, string>
        {
            ["ImportFixture.Lib"] = importContract["interfaceDigest"]!.GetValue<string>()
        }
    };
    object Gate(string name, string sidecar, Dictionary<string, string>? implementations) => new
    {
        name, assembly = "Imports/App/bin/ImportFixture.App.dll",
        method = "ImportFixture.Application::Entry(ulong)", profiles = scalar, proof = "ImportCaller.lean",
        theorem = "ExampleProof.correctness", imports = new[] { sidecar },
        importImplementations = implementations, pins.importSha256, pins.importInterfaceSha256
    };
    object[] gates = [Gate("import-caller", "Imports/ImportFixture.Lib.leancil.contracts",
        new() { ["ImportFixture.Lib"] = "Imports/Lib/bin/ImportFixture.Lib.dll" })];
    if (adjacentGate)
        gates = [.. gates, Gate("import-adjacent", "Imports/Lib/bin/ImportFixture.Lib.leancil.contracts", null)];
    File.WriteAllText(importManifest, JsonSerializer.Serialize(new
    {
        schema = 1, proofRoot = "Package", outputRoot = "ImportOutputs", gates
    }, new JsonSerializerOptions { DefaultIgnoreCondition = JsonIgnoreCondition.WhenWritingNull }));
}
ImportManifest(Sha(importLibrary));
var importRun = Execute([.. cli, "gates", importManifest, "--results", importResults]);
Expect(importRun.Code == 0, "A gate with contract imports failed:\n" + importRun.Output);
var importRow = Row(JsonDocument.Parse(File.ReadAllText(importResults)).RootElement.GetProperty("rows")
    .EnumerateArray().ToArray(), "production", gate: "import-caller");
var importReport = JsonDocument.Parse(File.ReadAllText(Path.Combine(Text(importRow, "output")!, "verified.json")))
    .RootElement;
var published = importReport.GetProperty("imports")[0];
var assurance = importRow.GetProperty("importAssurance");
Expect(Text(importRow, "status") == "verified" &&
    Text(published, "acceptedVia") == "published-certification" &&
    assurance.GetProperty("published").EnumerateArray().Single().GetString() == Text(published, "identity") &&
    assurance.GetProperty("assumed").GetArrayLength() == 0 && !assurance.GetProperty("locallyComposed").GetBoolean() &&
    importRun.Output.Contains("PUBLISHED import-caller/scalar/production", StringComparison.Ordinal) &&
    importRun.Output.Contains("1 conditional on published contracts", StringComparison.Ordinal),
    "A gate's caller did not verify conditionally on its imported contract", importRow);
var importPlan = Execute([.. cli, "gates", importManifest, "--plan", "1", "--changed", importSidecar,
    "--format", "json"]);
Expect(importPlan.Code == 0 && JsonDocument.Parse(importPlan.Stdout).RootElement.GetProperty("selected")
        .EnumerateArray().Select(id => id.GetString()).SequenceEqual(["import-caller/scalar/production"]),
    "A changed sidecar did not select the gate that imports it:\n" + importPlan.Output);
File.Copy(importSidecar, Path.Combine(importRoot, "Lib", "bin", Path.GetFileName(importSidecar)));
ImportManifest(Sha(importLibrary), adjacentGate: true);
var libraryPlan = Execute([.. cli, "gates", importManifest, "--plan", "1", "--changed", importLibrary,
    "--format", "json"]);
Expect(libraryPlan.Code == 0 && JsonDocument.Parse(libraryPlan.Stdout).RootElement.GetProperty("selected")
        .EnumerateArray().Select(id => id.GetString())
        .SequenceEqual(["import-caller/scalar/production", "import-adjacent/scalar/production"]),
    "A changed library did not select a gate that resolves it beside its sidecar:\n" + libraryPlan.Output);
ImportManifest(new string('0', 64));
var mispinned = Execute([.. cli, "gates", importManifest, "--results", importResults]);
var mispinnedRow = Row(JsonDocument.Parse(File.ReadAllText(importResults)).RootElement.GetProperty("rows")
    .EnumerateArray().ToArray(), "production", gate: "import-caller");
Expect(mispinned.Code != 0 && Text(mispinnedRow, "stage") == "extraction" &&
    !mispinnedRow.TryGetProperty("importAssurance", out _) &&
    Text(mispinnedRow, "error")!.Contains("Import implementation SHA-256 mismatch", StringComparison.Ordinal),
    "A gate's independent implementation pin did not reach extraction", mispinnedRow);
Console.WriteLine("PASS a gate's contract imports reach extraction, select it when changed and verify its caller");

// A published contract can depend on a second contract that its publisher assumes.
const string inherited = "Helper::System.UInt64 Helper.Ops::Read(System.UInt64)";
importContract["exports"]![0]!["assumedDependencies"] = JsonSerializer.SerializeToNode(new[]
{
    new { assemblyIdentity = "Helper", identity = inherited, assumption = "Read preserves its argument." }
});
BindContractInterface(importContract);
File.WriteAllText(importSidecar, importContract.ToJsonString());
ImportManifest(Sha(importLibrary));
var mixed = Execute([.. cli, "gates", importManifest, "--results", importResults]);
Expect(mixed.Code == 0, "The published caller with an inherited assumption failed:\n" + mixed.Output);
var mixedRow = JsonDocument.Parse(File.ReadAllText(importResults)).RootElement.GetProperty("rows")
    .EnumerateArray().Single();
var mixedImports = mixedRow.GetProperty("importAssurance");
Expect(Text(mixedRow, "status") == "verified-assuming" && Text(mixedRow, "outcome") == "verified-assuming" &&
    mixed.Output.Contains("PUBLISHED import-caller/scalar/production", StringComparison.Ordinal) &&
    mixed.Output.Contains("ASSUMING import-caller/scalar/production", StringComparison.Ordinal) &&
    mixedImports.GetProperty("published").EnumerateArray().Single().GetString() == Text(published, "identity") &&
    mixedImports.GetProperty("assumed").EnumerateArray().Single().GetString() == inherited &&
    !mixedImports.GetProperty("locallyComposed").GetBoolean(),
    "The caller must report both the published contract and its inherited assumption", mixedRow);

// A gate names referenced assemblies as `extract --reference` does; their bodies join its extraction.
File.WriteAllText(Path.Combine(package, "ReferenceEntry.lean"), """
    import Extracted
    import CIL.Safety.MethodContract

    /-! `Entry` with `AddOne` extracted from the gate's pinned reference. -/

    open CIL CIL.Safety
    namespace ReferenceEntry

    /-- The caller increments its argument without writing to any caller-owned storage. -/
    def contract : MethodContract W64 W64 where
      args input := [.scalar (.i64 input)]
      results value := [.scalar (.i64 value)]
      pre _ _ := True
      footprint _ := []
      post input _ _ value := value = input + 1

    /-- The call to the pinned implementation of `AddOne` meets the caller's contract. -/
    theorem correctness : contract.Holds Extracted.program 0 := by
      intro input memory _
      exact MethodContract.Holds.intro (c := contract) (input := input)
        memory.enterActivation.enterActivation (input + 1) ⟨32, rfl⟩
        ((Confined.enterActivation _ memory).trans (Confined.enterActivation _ _)) rfl
    #print axioms correctness

    end ReferenceEntry
    """);
var referenceManifest = Path.Combine(directory, "references.json");
const string ReferenceLibrary = "Imports/Lib/bin/ImportFixture.Lib.dll";
File.WriteAllText(referenceManifest, JsonSerializer.Serialize(new
{
    schema = 1, proofRoot = "Package", outputRoot = "ReferenceOutputs",
    defaults = new { references = new[] { ReferenceLibrary } },
    gates = new object[] { new
    {
        name = "reference-caller", assembly = "Imports/App/bin/ImportFixture.App.dll",
        method = "ImportFixture.Application::Entry(ulong)", profiles = scalar, proof = "ReferenceEntry.lean",
        theorem = "ReferenceEntry.correctness"
    }, new
    {
        name = "reference-root", assembly = ReferenceLibrary, references = Array.Empty<string>(),
        method = "ImportFixture.Library::AddOne(ulong)", profiles = scalar, proof = "ReferenceEntry.lean",
        theorem = "ReferenceEntry.correctness"
    }, new
    {
        name = "unrelated", assembly = secondAssembly, references = Array.Empty<string>(),
        method = "Methods::Second(ulong,ulong)", profiles = scalar, proof = "Second.lean",
        theorem = "Second.correctness"
    } }
}));
var referenceResults = Path.Combine(directory, "references-results.json");
var referenceRun = Execute([.. cli, "gates", referenceManifest, "--only", "reference-caller",
    "--results", referenceResults]);
var referenceRow = Row(JsonDocument.Parse(File.ReadAllText(referenceResults)).RootElement.GetProperty("rows")
    .EnumerateArray().ToArray(), "production", gate: "reference-caller");
Expect(referenceRun.Code == 0 && Text(referenceRow, "status") == "verified" &&
    JsonDocument.Parse(File.ReadAllText(Path.Combine(Text(referenceRow, "output")!, "identity.json"))).RootElement
        .GetProperty("references").EnumerateArray().Single().GetProperty("sha256").GetString() == Sha(importLibrary),
    "A gate's referenced assembly did not reach its extraction:\n" + referenceRun.Output, referenceRow);
var referencePlan = Execute([.. cli, "gates", referenceManifest, "--plan", "1", "--changed", importLibrary,
    "--format", "json"]);
Expect(referencePlan.Code == 0 && JsonDocument.Parse(referencePlan.Stdout).RootElement.GetProperty("selected")
        .EnumerateArray().Select(id => id.GetString())
        .SequenceEqual(["reference-caller/scalar/production", "reference-root/scalar/production"]),
    "A changed DLL must select just its own gate and the gate referencing it:\n" + referencePlan.Output);
Console.WriteLine("PASS a gate's referenced assembly is pinned in its extraction, selects it when changed and " +
    "verifies a caller through the reference's body");

// Reduced fixtures with shifted callee tokens, sequential vs explicit layout with identical computed
// offsets, stripped interfaces, changed method impl flags and different assembly version/name must
// match production semantically (`same` or `renamed`), while callee body or layout changes stay `different`.
var semanticDir = Path.Combine(directory, "Semantic");
var semanticProd = Path.Combine(semanticDir, "Prod");
var semanticFix = Path.Combine(semanticDir, "Fixture");
Directory.CreateDirectory(semanticProd);
Directory.CreateDirectory(semanticFix);
File.WriteAllText(Path.Combine(semanticProd, "SemanticProd.csproj"), """
    <Project Sdk="Microsoft.NET.Sdk">
      <PropertyGroup>
        <TargetFramework>net11.0</TargetFramework>
        <Optimize>true</Optimize>
        <AssemblyVersion>2.3.4.5</AssemblyVersion>
      </PropertyGroup>
    </Project>
    """);
File.WriteAllText(Path.Combine(semanticProd, "Pair.cs"), """
    using System.Runtime.CompilerServices;
    using System.Runtime.InteropServices;
    public interface IExtraMarker { }
    [StructLayout(LayoutKind.Explicit, Size = 16)]
    public struct Pair : IExtraMarker
    {
        [FieldOffset(0)] public ulong Low;
        [FieldOffset(8)] public ulong High;
        public static ulong Pad1(ulong x) => x;
        public static ulong Pad2(ulong x) => x;
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static ulong Combine(in Pair value) => SetSum(value.Low, value.High);
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static ulong SetSum(ulong a, ulong b) => unchecked(a + b);
    }
    """);
File.WriteAllText(Path.Combine(semanticFix, "SemanticFixture.csproj"), """
    <Project Sdk="Microsoft.NET.Sdk">
      <PropertyGroup>
        <TargetFramework>net11.0</TargetFramework>
        <Optimize>true</Optimize>
        <AssemblyVersion>0.0.0.0</AssemblyVersion>
        <DefineConstants>$(DefineConstants);$(SemanticCase)</DefineConstants>
      </PropertyGroup>
    </Project>
    """);
File.WriteAllText(Path.Combine(semanticFix, "Pair.cs"), """
    using System.Runtime.CompilerServices;
    using System.Runtime.InteropServices;
    #if ChangedLayout
    [StructLayout(LayoutKind.Explicit, Size = 24)]
    public struct Pair
    {
        [FieldOffset(0)] public ulong Low;
        [FieldOffset(16)] public ulong High;
        public static ulong Combine(in Pair value) => SetSum(value.Low, value.High);
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static ulong SetSum(ulong a, ulong b) => unchecked(a + b);
    }
    #else
    [StructLayout(LayoutKind.Sequential)]
    public struct Pair
    {
        public ulong Low;
        public ulong High;
    #if RenamedCallee
        public static ulong Combine(in Pair value) => AddLimbs(value.Low, value.High);
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static ulong AddLimbs(ulong a, ulong b) => unchecked(a + b);
    #elif ChangedCallee
        public static ulong Combine(in Pair value) => SetSum(value.Low, value.High);
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static ulong SetSum(ulong a, ulong b) => a ^ b;
    #else
        public static ulong Combine(in Pair value) => SetSum(value.Low, value.High);
        [MethodImpl(MethodImplOptions.NoInlining)]
        internal static ulong SetSum(ulong a, ulong b) => unchecked(a + b);
    #endif
    }
    #endif
    """);
// Gate theorems about Combine's extraction that name its methods through bind_method, directly and under HoldsGiven.
// The contract holds vacuously, so only the method each statement names decides its gate.
File.WriteAllText(Path.Combine(package, "PairClaims.lean"), """
    import Extracted
    import CIL.MethodIdentity
    import CIL.Safety.MethodContract
    import CIL.Safety.Imports
    open CIL.Safety
    namespace PairClaims
    bind_method combine combineBody := "System.UInt64 Pair::Combine(Pair&)"
    bind_method setSum setSumBody := "System.UInt64 Pair::SetSum(System.UInt64,System.UInt64)"
    /-- No input meets the precondition. -/
    def contract : MethodContract Unit where
      args _ := []
      pre _ _ := False
      footprint _ := []
      post _ _ _ _ := True
    /-- The contract holds of any method of any program. -/
    theorem vacuous (program : CIL.Program) (method : Nat) : contract.Holds program method :=
      fun _ _ impossible => False.elim impossible
    /-- The entry method, named by its binding. -/
    theorem entry : contract.Holds Extracted.program combine := vacuous _ _
    /-- The callee, named by its binding. -/
    theorem callee : contract.Holds Extracted.program setSum := vacuous _ _
    /-- The entry method in every linked program whose imports hold. -/
    theorem givenEntry : HoldsGiven Extracted.program (fun _ => True)
        (fun linked => contract.Holds linked combine) :=
      HoldsGiven.closed fun linked _ => vacuous linked combine
    /-- The callee in every linked program whose imports hold. -/
    theorem givenCallee : HoldsGiven Extracted.program (fun _ => True)
        (fun linked => contract.Holds linked setSum) :=
      HoldsGiven.closed fun linked _ => vacuous linked setSum
    /-- A claim about the base program, not the linked one. -/
    theorem givenBase : HoldsGiven Extracted.program (fun _ => True)
        (fun _ => contract.Holds Extracted.program combine) :=
      HoldsGiven.closed fun _ _ => vacuous _ _
    /-- The entry method under a premise no linked program meets. -/
    theorem givenFalse : HoldsGiven Extracted.program (fun _ => False)
        (fun linked => contract.Holds linked combine) := by
      intro linked links premise
      exact premise.elim
    #print axioms entry
    #print axioms callee
    #print axioms givenEntry
    #print axioms givenCallee
    #print axioms givenBase
    #print axioms givenFalse
    end PairClaims

    """);
// Register the forged module only after the import gates, where it would shadow the generated module.
File.AppendAllText(Path.Combine(package, "lakefile.toml"), "[[lean_lib]]\nname = \"ExtractedImports\"\n");
File.WriteAllText(Path.Combine(package, "ExtractedImports.lean"), """
    import CIL.Instructions
    def Extracted.ImportsHold (_ : CIL.Program) : Prop := False

    """);
File.WriteAllText(Path.Combine(package, "PairForgedClaims.lean"), """
    import Extracted
    import ExtractedImports
    import CIL.MethodIdentity
    import CIL.Safety.MethodContract
    import CIL.Safety.Imports
    open CIL.Safety
    namespace PairForgedClaims
    bind_method combine combineBody := "System.UInt64 Pair::Combine(Pair&)"
    /-- A contract whose postcondition no method meets. -/
    def contract : MethodContract Unit where
      args _ := []
      pre _ _ := True
      footprint _ := []
      post _ _ _ _ := False
    /-- The entry method under the consumer's unsatisfiable premise. -/
    theorem givenForged : HoldsGiven Extracted.program Extracted.ImportsHold
        (fun linked => contract.Holds linked combine) := by
      intro linked links premise
      exact False.elim premise
    #print axioms givenForged
    end PairForgedClaims

    """);
(string Theorem, string? Refusal)[] claims =
[
    ("entry", null), ("callee", "of method 1, System.UInt64 Pair::SetSum"), ("givenEntry", null),
    ("givenCallee", "of method 1, System.UInt64 Pair::SetSum"), ("givenBase", "does not state a contract's Holds"),
    ("givenFalse", "does not state a contract's Holds"),
    ("givenForged", "requires an import premise but the extraction has no imports")
];
var semanticManifest = Path.Combine(directory, "semantic-gates.json");
var semanticResults = Path.Combine(directory, "semantic-results.json");
File.WriteAllText(semanticManifest, JsonSerializer.Serialize(new
{
    schema = 1, proofRoot = "Package", outputRoot = "SemanticOutputs", generatedRoot = "SemanticGenerated",
    projects = new Dictionary<string, object>
    {
        ["prod"] = new { path = "Semantic/Prod/SemanticProd.csproj", assembly = "SemanticProd.dll",
            properties = new Dictionary<string, string> { ["Configuration"] = "Release" } },
        ["fixture"] = new { path = "Semantic/Fixture/SemanticFixture.csproj", assembly = "SemanticFixture.dll",
            properties = new Dictionary<string, string> { ["Configuration"] = "Release" } }
    },
    gates = new object[]
    {
        new
        {
            name = "pair", build = new { project = "prod" }, method = "Pair::Combine(Pair&)",
            profiles = scalar, proof = "Trivial.lean", theorem = "Trivial.holds",
            variants = new object[]
            {
                new { name = "same-metadata", build = new { project = "fixture",
                        properties = new Dictionary<string, string> { ["SemanticCase"] = "SameMetadata" } },
                    expect = "unchanged", program = "same" },
                new { name = "renamed-callee", build = new { project = "fixture",
                        properties = new Dictionary<string, string> { ["SemanticCase"] = "RenamedCallee" } },
                    expect = "unchanged", program = "renamed" },
                new { name = "changed-callee", build = new { project = "fixture",
                        properties = new Dictionary<string, string> { ["SemanticCase"] = "ChangedCallee" } },
                    expect = "unchanged", program = "different" },
                new { name = "changed-layout", build = new { project = "fixture",
                        properties = new Dictionary<string, string> { ["SemanticCase"] = "ChangedLayout" } },
                    expect = "unchanged", program = "different" }
            }
        }
    }.Concat(claims.Select(claim => new
    {
        name = "claim-" + claim.Theorem, build = new { project = "prod" }, method = "Pair::Combine(Pair&)",
        profiles = scalar, proof = claim.Theorem == "givenForged" ? "PairForgedClaims.lean" : "PairClaims.lean",
        theorem = (claim.Theorem == "givenForged" ? "PairForgedClaims." : "PairClaims.") + claim.Theorem
    })).ToArray()
}));
// Only the unchanged variants run: production's placeholder theorem states no contract and would fail its gate.
string[] semanticVariants = ["same-metadata", "renamed-callee", "changed-callee", "changed-layout"];
var semanticRun = Execute([.. cli, "gates", semanticManifest, "--results", semanticResults,
    .. semanticVariants.SelectMany(variant => new[] { "--only", "pair/scalar/" + variant })]);
Expect(semanticRun.Code == 0, "Semantic program comparison gate failed:\n" + semanticRun.Output);
var semanticRows = JsonDocument.Parse(File.ReadAllText(semanticResults)).RootElement.GetProperty("rows")
    .EnumerateArray().ToArray();
foreach (var variantName in semanticVariants)
{
    var variantRow = Row(semanticRows, variantName, gate: "pair");
    Expect(Text(variantRow, "status") == "unchanged" && Text(variantRow, "program") == "passed",
        $"Semantic program variant {variantName} did not classify as expected", variantRow);
}
Console.WriteLine("PASS program comparison ignores callee tokens, layout kind, interfaces, " +
    "impl flags and assembly version");
var claimResults = Path.Combine(directory, "claim-results.json");
var claimRun = Execute([.. cli, "gates", semanticManifest, "--results", claimResults,
    .. claims.SelectMany(claim => new[] { "--only", $"claim-{claim.Theorem}/scalar/production" })]);
var claimRows = JsonDocument.Parse(File.ReadAllText(claimResults)).RootElement.GetProperty("rows").EnumerateArray()
    .ToArray();
foreach (var (theorem, refusal) in claims)
{
    var row = Row(claimRows, "production", gate: "claim-" + theorem);
    Expect(refusal is null ? Text(row, "status") == "verified"
        : Text(row, "status") == "failed" && Text(row, "stage") == "statement identity" &&
            Text(row, "error")!.Contains(refusal, StringComparison.Ordinal),
        "A gate theorem naming its method through a binding or HoldsGiven was misjudged:\n" + claimRun.Output, row);
}
Expect(claimRun.Code == 1, "Refused gate theorems did not fail the run:\n" + claimRun.Output);
Console.WriteLine("PASS gate theorems name their entry method through bind_method and HoldsGiven");

void CheckExpectedContract(string baseline, string reordered)
{
    const string constant = "Reviewed.contract";
    const string vacuous = "Vacuous.contract";
    var reviewed = "import CIL.Safety.MethodContract\nopen CIL.Safety\n" +
        ArithmeticContract("Reviewed", "+") + "\n" + ArithmeticContract("Other", "+") + "\n" +
        ArithmeticContract("Vacuous", "+").Replace("pre _ _ := True", "pre _ _ := False") + "\n";
    using var verifier = new Program();
    var digest = verifier.ContractClosureDigest(Path.Combine(directory, "review-probe"), "FirstSupport",
        reviewed, constant);
    var impossible = verifier.ContractClosureDigest(Path.Combine(directory, "vacuous-probe"), "FirstSupport",
        reviewed, vacuous);
    var support = Path.Combine(package, "FirstSupport.lean");
    var original = File.ReadAllText(support);
    var catalog = Path.Combine(package, "Reviewed.json");
    var pinnedManifest = Path.Combine(directory, "pinned.json");
    var pinnedResults = Path.Combine(directory, "pinned-results.json");
    File.WriteAllText(Path.Combine(package, "Reviewed.lean.in"),
        Correctness("@name@", "First", "+", sharedContract: true) + """
        /-- The reviewed operation returns on an admitted pair of words. -/
        theorem @name@.exampleCall : @name@.contract.HasReturn Extracted.program 0 :=
          @name@.correctness.hasReturn (0, 1) Memory.empty_wellFormed rfl (by simp [@name@.contract])
        #print axioms @name@.exampleCall

        /-- A correctness theorem alone can admit no inputs at all. -/
        theorem Vacuous.correctness : Vacuous.contract.Holds Extracted.program 0 :=
          fun _ _ impossible => False.elim impossible
        #print axioms Vacuous.correctness
        """ + "\n");
    File.WriteAllText(pinnedManifest, JsonSerializer.Serialize(new
    {
        schema = 1, proofRoot = "Package", outputRoot = "PinnedOutputs", defaults = new { assembly = baseline },
        catalogs = new[] { "Package/Reviewed.json" }, gates = Array.Empty<object>()
    }));
    void Catalog(string name, string sha256, bool empty = false)
    {
        var family = new
        {
            template = "Reviewed.lean.in", rows = new[] { new { name, sha256 } },
            gate = new
            {
                name = "pin", method = "Methods::First(ulong,ulong)", profiles = scalar,
                proof = "Sum.lean", theorem = empty ? "Vacuous.correctness" : "@name@.correctness",
                expectedContract = new
                {
                    constant = empty ? vacuous : constant, sha256 = "@sha256@",
                    witness = new { theorem = "@name@.exampleCall", kind = "method-return" }
                },
                variants = new[] { new { name = "swap", assembly = reordered,
                    expect = "certifies", program = "different" } }
            }
        };
        File.WriteAllText(catalog, JsonSerializer.Serialize(new
        {
            schema = 1, generatedRoot = "ReviewedBindings", families = new[] { family }
        }));
    }
    JsonElement[] RunPinned(string? failure = null)
    {
        string[] only = failure is null ? [] : ["--only", "pin/scalar/production"];
        var run = Execute([.. cli, "gates", pinnedManifest, "--results", pinnedResults, .. only]);
        Expect(run.Code == (failure is null ? 0 : 1), "Unexpected contract check result:\n" + run.Output);
        var rows = JsonDocument.Parse(File.ReadAllText(pinnedResults)).RootElement.GetProperty("rows")
            .EnumerateArray().ToArray();
        if (failure is null) return rows;
        var row = rows.Single();
        Expect(Text(row, "id") == "pin/scalar/production" && Text(row, "status") == "failed" &&
            Text(row, "error")!.Contains(failure, StringComparison.Ordinal) &&
            !File.Exists(Path.Combine(Text(row, "output")!, "verified.json")),
            "An unexpected contract was certified or the failure did not name its gate:\n" + run.Output, row);
        return rows;
    }
    try
    {
        File.WriteAllText(support, reviewed);
        Catalog("Reviewed", digest);
        var rows = RunPinned();
        Expect(rows.Length == 2 && StatementStatus(Row(rows, "swap", gate: "pin")) == "same",
            "The variant did not prove production's reviewed statement");
        foreach (var row in rows)
        {
            var report = JsonDocument.Parse(File.ReadAllText(Path.Combine(Text(row, "output")!, "verified.json")));
            var identity = report.RootElement.GetProperty("statementIdentity");
            var pin = identity.GetProperty("expectedContract");
            var witness = identity.GetProperty("nonVacuity");
            Expect(Text(witness, "theorem") == "Reviewed.exampleCall" &&
                Text(witness, "scope") == "oneModelExecution" && Text(witness, "domainCoverage") == "notChecked" &&
                Text(row.GetProperty("nonVacuity"), "kind") == "method-return", "Missing execution evidence", row);
            Expect(Text(pin, "constant") == constant && Text(pin, "sha256") == digest &&
                Text(row.GetProperty("expectedContract"), "sha256") == digest,
                "A gate or certificate omitted the reviewed contract", row);
        }
        // Both theorems replay, but the permitted call witnesses the other contract.
        Catalog("Reviewed", impossible, empty: true);
        RunPinned("execution witness Reviewed.exampleCall");
        // A cached proof of the old request cannot satisfy a different digest.
        Catalog("Reviewed", new string('0', 64));
        RunPinned("closure SHA-256");
        Catalog("Other", digest);
        RunPinned("Expected contract " + constant);
        Catalog("Reviewed", digest);
        File.WriteAllText(support, reviewed.Replace("pre _ _ := True", "pre input _ := input.1 = 0"));
        RunPinned("closure SHA-256");
    }
    finally
    {
        File.WriteAllText(support, original);
    }
    Console.WriteLine("PASS reviewed catalog contract, generated proof, variant, stale digest and changed premise");
}

static void CheckContractSpineScaling()
{
    const int shortSpine = 2_000;
    const int longSpine = 32_000;
    const double maximumGrowth = 2.0 * longSpine / shortSpine;
    var shortTerm = Statement(shortSpine);
    var longTerm = Statement(longSpine);
    var warmup = Stopwatch.StartNew();
    do
    {
        Walk(shortTerm);
        Walk(longTerm);
    } while (warmup.ElapsedMilliseconds < 250);

    var shorter = Measure(shortTerm);
    var longer = Measure(longTerm);
    var growth = longer / shorter;
    var timing = $"""{shortSpine}: {shorter:F3} ms, {longSpine}: {longer:F3} ms, growth {growth:F1}x""";
    if (growth >= maximumGrowth)
        throw new InvalidOperationException($"""Contract spine walk exceeded its {maximumGrowth}x limit: {timing}""");
    Console.WriteLine($"""PASS contract spine walk: {timing}""");

    static JsonElement Statement(int applications)
    {
        object[][] nodes = new object[applications + 2][];
        string[] module = ["CIL", "Safety", "MethodContract"];
        string[] name = [.. module, "Holds"];
        nodes[0] = ["const", module, name, Array.Empty<string>()];
        nodes[1] = ["nat", 0];
        int root = 0;
        for (int index = 2; index < nodes.Length; index++)
        {
            nodes[index] = ["app", root, 1];
            root = index;
        }
        return JsonSerializer.SerializeToElement(new { levelParams = Array.Empty<string>(), nodes, root });
    }

    static double Measure(JsonElement term)
    {
        const int samples = 5;
        var minimumSampleTime = TimeSpan.FromMilliseconds(20);
        var times = new double[samples];
        for (int sample = 0; sample < samples; sample++)
        {
            long start = Stopwatch.GetTimestamp();
            int walks = 0;
            TimeSpan elapsed;
            do
            {
                Walk(term);
                walks++;
                elapsed = Stopwatch.GetElapsedTime(start);
            } while (elapsed < minimumSampleTime);
            times[sample] = elapsed.TotalMilliseconds / walks;
        }
        Array.Sort(times);
        return times[samples / 2];
    }

    static void Walk(JsonElement term)
    {
        if (!IdentityExtractor::Program.StatesContract(term))
            throw new InvalidOperationException("Contract spine did not resolve to MethodContract.Holds");
    }
}

static void CheckProcessInitDiagnostics()
{
    static string Capture(string stage, string message)
    {
        var original = Console.Error;
        using var writer = new StringWriter();
        Console.SetError(writer);
        try
        {
            var failure = new IdentityExtractor::Nethermind.LeanCIL.CliFailure(stage,
                new InvalidOperationException(message));
            IdentityExtractor::Nethermind.LeanCIL.CliDiagnostics.Write(failure, stage, invalid: true);
            return writer.ToString();
        }
        finally { Console.SetError(original); }
    }
    var checkoutDiag = Capture("Lean library build",
        "Command failed (-1073741502): git checkout --no-overlay HEAD\n");
    var auditDiag = Capture("kernel replay",
        "Command failed (-1073741502): leancil-audit req.json res.json\n");
    foreach (var (name, text, stage) in new[]
        { ("checkout", checkoutDiag, "Lean library build"), ("audit", auditDiag, "kernel replay") })
    {
        if (!text.Contains("0xC0000142", StringComparison.Ordinal) ||
            !text.Contains("STATUS_DLL_INIT_FAILED", StringComparison.Ordinal) ||
            !text.Contains($"  Stage: {stage}", StringComparison.Ordinal) ||
            !text.Contains("not a proof failure", StringComparison.Ordinal) ||
            !text.Contains("Details:\nCommand failed (-1073741502):", StringComparison.Ordinal))
            throw new InvalidOperationException($"Missing 0xC0000142 diagnostic for {name}:\n{text}");
    }
    Console.WriteLine("PASS CLI diagnostics classify 0xC0000142 process-init failures distinctly");
}

static void CheckOutlineParameters()
{
    static bool UsesX(string term) =>
        IdentityExtractor::Nethermind.LeanCIL.ProofOutline.MentionsParameter(term, "x");
    if (!UsesX("(x + 1)") || !UsesX("x.field") || !UsesX("obj.x + x") ||
        UsesX("x1") || UsesX("_x") || UsesX("obj.x") || UsesX("x_value"))
        throw new InvalidOperationException("An outline parameter must match a whole, unqualified name.");
    Console.WriteLine("PASS outline parameter names distinguish fields and longer binders");
}

// A gate's theorem must state a contract's Holds of the extracted program at the entry method the gate names.
static void CheckGateClaims()
{
    var identity = JsonDocument.Parse("""
        { "entry": "Entry()", "methods": [ { "signature": "Entry()" }, { "signature": "Callee()" } ] }
        """).RootElement;
    string? Problem(string? program, int? method) => IdentityExtractor::Program.GateClaimProblem("Gate.correctness",
        new IdentityExtractor::Program.AuditClaim("CIL.Safety.MethodContract.Holds", program, method, false), identity);
    if (Problem("Extracted.program", 0) is { } accepted)
        throw new InvalidOperationException("A Holds of the entry method was refused: " + accepted);
    foreach (var (problem, expected) in new[]
    {
        (IdentityExtractor::Program.GateClaimProblem("Gate.correctness", null, identity),
            "does not state a contract's Holds"),
        (Problem("Extracted.program", 1), "of method 1, Callee()"),
        (Problem("Extracted.program", 2), "names none of the extraction's 2 methods"),
        (Problem("Extracted.program", null), "of method that is not a numeral"),
        (Problem("Other.program", 0), "of Other.program"),
        (Problem(null, 0), "of a program that is not a constant"),
        (IdentityExtractor::Program.GateClaimProblem("Gate.correctness", new IdentityExtractor::Program.AuditClaim(
            "CIL.Safety.MethodContract.Holds", "Extracted.program", 0, usesImports: true), identity),
            "requires an import premise but the extraction has no imports"),
        (IdentityExtractor::Program.GateClaimProblem("Gate.correctness", new IdentityExtractor::Program.AuditClaim(
            "CIL.Safety.MethodContract.Holds", "Extracted.program", 0, null), identity),
            "did not report whether it holds under an import premise")
    })
        if (problem?.Contains(expected, StringComparison.Ordinal) != true)
            throw new InvalidOperationException($"A gate claim was not refused with \"{expected}\": {problem}");
    foreach (var slots in new[] { "imports", "interfaceContracts" })
    {
        using var imported = JsonDocument.Parse($$"""
            { "entry": "Entry()", "methods": [ { "signature": "Entry()" } ], "{{slots}}": [ { "slot": 0 } ] }
            """);
        var claim = new IdentityExtractor::Program.AuditClaim(
            "CIL.Safety.MethodContract.Holds", "Extracted.program", 0, usesImports: true);
        if (IdentityExtractor::Program.GateClaimProblem("Gate.correctness", claim, imported.RootElement) is { } refused)
            throw new InvalidOperationException($"A Holds under the premise from {slots} was refused: {refused}");
    }
    Console.WriteLine("PASS gate theorems state a contract's Holds of the entry method they name");
}
