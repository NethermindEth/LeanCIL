#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include PreparedLeanFixtures.cs
#:include ../scripts/Checking/BatchVerification.cs
#:include RejectedEvidence.cs
#:include GeneratedEvidence.cs
#:include ../scripts/CI/RuntimeProfileValidation.cs
#:include PinnedMetadata.cs

using System.Text.RegularExpressions;
using System.Reflection;
using System.Text.Json;
using System.Text.Json.Nodes;
using Mono.Cecil;
using Mono.Cecil.Cil;

using var verification = new Program();
var output = At("artifacts/FeatureEvidence");
Directory.CreateDirectory(output);
var rejected = new RejectedEvidence(output);
// Exercise the production validator, unknown profile names and custom profile rules.
verification.EnsureExtractorBuilt();
var profileType = Assembly.Load(File.ReadAllBytes(ExtractorPath))
    .GetType("Nethermind.LeanCIL.FeatureProfile", throwOnError: true)!;
var selectProfile = profileType.GetMethod("Select", BindingFlags.Static | BindingFlags.NonPublic)!;
object SelectProfile(string name) => selectProfile.Invoke(null, [name])!;
var jsonOptions = new JsonSerializerOptions { PropertyNamingPolicy = JsonNamingPolicy.CamelCase };
var sharedCases = RuntimeProfileValidation.Observations(
    Directory.GetFiles(At("docs/evidence/runtime-profiles"), "*.json")).ToList();
void RejectObservation(JsonNode observations, string name, string getter)
{
    var observationPath = Path.Combine(output, $"{name}.json");
    File.WriteAllText(observationPath, observations.ToJsonString());
    try
    {
        _ = RuntimeProfileValidation.Observations([observationPath]).ToList();
        throw new InvalidOperationException($"{getter} observation accepted: {name}");
    }
    catch (InvalidDataException error) when (error.Message.Contains(getter, StringComparison.Ordinal)) { }
    Console.WriteLine($"PASS {getter} observation rejected: {name}");
}

var missingWidth = JsonNode.Parse(File.ReadAllText(At("docs/evidence/runtime-profiles/windows-x64-net11.json")))!;
missingWidth[0]!["observed"]!.AsObject().Remove("vector512Accelerated");
RejectObservation(missingWidth, "missing-vector-width", "vector512Accelerated");

// Getters read each nested class, such as AdvSimd.Arm64 or Aes.X64, as its base class, so observations
// that omit or split a nested flag are refused.
foreach (var (nested, baseFlag, getter, _) in RuntimeProfileValidation.NestedGetters)
{
    var evidence = nested is "advSimd64" or "armAes64" or "armSha364"
        ? "macos-arm64-net11.json" : "windows-x64-net11.json";
    var recorded = JsonNode.Parse(File.ReadAllText(At($"docs/evidence/runtime-profiles/{evidence}")))!;
    foreach (var (name, mutate) in new (string, Action<JsonObject>)[]
    {
        ("missing", observed => observed.Remove(nested)),
        ("split", observed => observed[nested] = !observed[baseFlag]!.GetValue<bool>())
    })
    {
        var observations = recorded.DeepClone();
        mutate(observations[0]!["observed"]!.AsObject());
        RejectObservation(observations, $"{nested}-{name}", getter);
    }
}
foreach (var name in new[] { "scalar", "x64-sse42", "x64-v3", "x64-v4", "arm64-advsimd" })
    sharedCases.Add((JsonSerializer.Serialize(SelectProfile(name), jsonOptions), true));
foreach (var name in new[] { "x64-avx2", "x64-avx2-bmi1", "x64-avx512", "x64-avx512-bmi1",
    "x64-bmi2", "x64-vector256", "x64-sse41", "arm64-armbase" })
{
    try { _ = SelectProfile(name); throw new InvalidOperationException("Unknown profile accepted: " + name); }
    catch (TargetInvocationException exception) when (exception.InnerException is ArgumentException invalidProfile &&
        invalidProfile.Message == $"Unknown execution profile: {name}") { }
}
foreach (var (name, flag, value, accepted) in new[]
{
    ("x64-v3", "bmi1", false, false), ("x64-v3", "bmi2", false, false),
    ("x64-v3", "vector256Accelerated", false, true), ("x64-v3", "vector128Accelerated", false, false),
    ("x64-sse42", "sse42", false, false), ("x64-sse42", "vector256Accelerated", true, false),
    ("x64-v4", "avx512FVL", false, false), ("x64-v4", "avx512DQ", false, false),
    ("x64-v4", "avx512DQVL", false, false), ("arm64-advsimd", "advSimd", false, false),
    ("arm64-advsimd", "vector128Accelerated", false, false), ("arm64-advsimd", "vector256Accelerated", true, false),
    // VBMI is an optional group above AVX-512: x64-v4 may add it, but nothing below v4 may.
    ("x64-v4", "avx512Vbmi", true, true), ("x64-v3", "avx512Vbmi", true, false),
    ("arm64-advsimd", "avx512Vbmi", true, false),
    // AES is an optional group on each architecture that needs only that architecture's base.
    ("x64-sse42", "aes", true, true), ("x64-v4", "aes", true, true), ("arm64-advsimd", "aes", true, false),
    ("arm64-advsimd", "armAes", true, true), ("x64-v4", "armAes", true, false), ("scalar", "aes", true, false),
    ("scalar", "armAes", true, false),
    // ARM64 SHA3 is likewise its own group, which needs only ArmBase.
    ("arm64-advsimd", "armSha3", true, true), ("x64-v4", "armSha3", true, false), ("scalar", "armSha3", true, false),
    // Vector512 acceleration needs AVX-512; x64-v4 may add it, but nothing below v4 may.
    ("x64-v4", "vector512Accelerated", true, true), ("x64-v3", "vector512Accelerated", true, false),
    ("arm64-advsimd", "vector512Accelerated", true, false), ("scalar", "vector512Accelerated", true, false)
})
{
    var profile = JsonSerializer.SerializeToNode(SelectProfile(name), jsonOptions)!;
    profile[flag] = JsonValue.Create(value);
    sharedCases.Add((profile.ToJsonString(), accepted));
    var profilePath = Path.Combine(output, $"{name}-{flag}.json");
    File.WriteAllText(profilePath, profile.ToJsonString());
    try
    {
        _ = SelectProfile("@" + profilePath);
        if (!accepted) throw new InvalidOperationException("Split runtime group accepted: " + profilePath);
    }
    catch (TargetInvocationException exception) when (!accepted && exception.InnerException is InvalidDataException) { }
}
Console.WriteLine("PASS runtime profile groups, unknown profiles and reduced vector width");
// One preferred vector width gates both, so Vector512 acceleration without Vector256 is rejected.
var wideOnly = JsonSerializer.SerializeToNode(SelectProfile("x64-v4"), jsonOptions)!;
wideOnly["vector256Accelerated"] = false;
wideOnly["vector512Accelerated"] = true;
sharedCases.Add((wideOnly.ToJsonString(), false));
// No .NET 11 x64 process reports SSE2 without SSSE3, SSE4.1 and SSE4.2, so that set is rejected with the gap.
var belowBaseline = JsonSerializer.SerializeToNode(SelectProfile("x64-sse42"), jsonOptions)!;
foreach (var flag in new[] { "ssse3", "sse41", "sse42" }) belowBaseline[flag] = false;
belowBaseline["name"] = "sse2-only";
sharedCases.Add((belowBaseline.ToJsonString(), false));
var belowBaselinePath = Path.Combine(output, "sse2-only.json");
File.WriteAllText(belowBaselinePath, belowBaseline.ToJsonString());
const string missingBaseline = "sse2-only: below the .NET 11 x64 baseline (x86-64-v2); missing Ssse3, Sse41, Sse42";
try
{
    _ = SelectProfile("@" + belowBaselinePath);
    throw new InvalidOperationException("Profile below the x64 baseline accepted: " + belowBaselinePath);
}
catch (TargetInvocationException exception) when (exception.InnerException is InvalidDataException below &&
    below.Message.Contains(missingBaseline, StringComparison.Ordinal)) { }
try
{
    _ = SelectProfile("x64-sse2");
    throw new InvalidOperationException("Built-in profile below the x64 baseline accepted: x64-sse2");
}
catch (TargetInvocationException exception) when (exception.InnerException is ArgumentException unknown &&
    unknown.Message.Contains("Unknown execution profile: x64-sse2", StringComparison.Ordinal)) { }
Console.WriteLine("PASS x64 feature sets below the .NET 11 baseline rejected with the missing sets");
RequireLeanFixtures("CIL.Extraction.Features", "CIL.SymbolicExecution", "CIL.Safety.Execution");
var sharedEvidence = Path.Combine(output, "RuntimeProfiles.lean");
RuntimeProfileValidation.Check(sharedCases, ExtractorPath, sharedEvidence);
Run(["lake", "env", "lean", sharedEvidence], cwd: verification.CheckoutPackage());
RequireLeanFixtures("Tests.FeatureEvidence");
var assembly = At("Examples/Assembly/bin/Examples.dll");
var folder = Path.Combine(output, "CompiledLoop");
Run(Extract("extract", assembly, "Examples", "Loops::FeatureCountdown(uint)", folder, "scalar"));
var path = Path.Combine(folder, "Extracted.lean");
var baseline = File.ReadAllText(path);
const string featureObligation = "method0_features_validated";
var control = CheckedEvidenceControl(baseline, NarrowEvidence(baseline, featureObligation),
    [featureObligation], 0);
var checkedPath = Path.Combine(folder, "Checked.lean");
File.WriteAllText(checkedPath, baseline + control);
Run(["lake", "env", "lean", checkedPath], cwd: verification.CheckoutPackage());

void Reject(string name, string mutated)
{
    if (mutated == baseline) throw new InvalidOperationException("Feature mutation did not change source: " + name);
    var target = Path.Combine(output, name + ".lean");
    File.WriteAllText(target, NarrowEvidence(mutated, featureObligation));
    rejected.Add(target, "PASS feature certificate rejects " + name,
        "Extraction.FeatureFlowValid", "is false");
}

string MutateState(string source, string update) => FeatureLayoutPattern.FeatureStates.Replace(source,
    match => $"""{match.Groups[1].Value}({match.Groups[2].Value}).{update}""");

// Each mutation checks feature flow independently, without unrelated validator proofs
// or instruction lookup equations that could reject it for a different reason.
Reject("wrong-feature", ForgeDecodedInstruction(baseline, 0, 3, "fun _ => .call { owner := .atom Extraction.intrinsicsScope \"System.Runtime.Intrinsics.X86.Sse2\" .classType, " +
    "name := name!\"get_IsSupported\", hasThis := false, genericArity := 0, returnType := .primitive .boolean, parameters := [] }"));
Reject("wrong-branch", ForgeDecodedInstruction(baseline, 0, 4, "fun _ => .brfalse 11"));
Reject("forged-constant", baseline.Replace("stack := [some (BitVec.ofInt 32 (0))]", "stack := [some (BitVec.ofInt 32 (1))]"));
Reject("malformed-entry", MutateState(baseline, "set 0 (some { stack := [], locals := [(0, BitVec.ofInt 32 (0))] })"));
Reject("false-pruned-successor", MutateState(baseline, "set 10 none"));
Reject("omitted-states", MutateState(baseline, "take 17"));
var unsupported = Execute(Extract("extract", assembly, "Examples", "Loops::FeatureCountdown(uint)",
    Path.Combine(output, "EnabledUnsupported"), "x64-v3"));
if (unsupported.Code == 0 || !unsupported.Output.Contains("Unsupported instruction"))
    throw new InvalidOperationException("Enabled feature failed to expose unsupported array code: " + unsupported.Output);
// X86Base.X64 and Vector128 getters decide their branches from the profile alone.
var capabilitiesQueue = new GeneratedQueue(verification, assembly);

static void WriteResultProof(string path, int value) =>
    File.WriteAllText(path, $$"""
        import Extracted
        import CIL.Safety.Execution
        namespace ExampleProof
        theorem correctness :
            (CIL.Safety.invoke Extracted.program 64 0 [] CIL.Safety.Memory.empty).map Prod.snd =
              .ok [.scalar (.i32 {{value}})] := by rfl
        #print axioms correctness
        end ExampleProof

        """);

var platformResult = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.Capabilities")!
    .GetMethod("Platform")!.Invoke(null, []);
if (!Equals(platformResult, 17)) throw new InvalidOperationException("Platform comparison requires a 64-bit process");
foreach (var (profile, flags) in new[] { ("scalar", 0), ("x64-v3", 3), ("arm64-advsimd", 2), ("x64-sse42", 3) })
{
    var capabilities = Path.Combine(output, "Capabilities-" + profile);
    Directory.CreateDirectory(capabilities);
    var proof = Path.Combine(capabilities, "Proof.lean");
    WriteResultProof(proof, flags);
    capabilitiesQueue.Add(new("Capabilities::Flags()", proof, Path.Combine(capabilities, "Verified"), Profile: profile),
        () => Console.WriteLine($"PASS Capabilities::Flags under {profile} returns {flags}"));
    var platform = Path.Combine(capabilities, "Platform.lean");
    WriteResultProof(platform, 17);
    capabilitiesQueue.Add(new("Capabilities::Platform()", platform, Path.Combine(capabilities, "Platform"), Profile: profile),
        () => Console.WriteLine($"PASS platform constants and pruned unsupported branch under {profile}"));
    // AdvSimd.Arm64 and AdvSimd share one answer, so ArmFlags is 0 or 3 and never 1 or 2.
    var armFlags = profile == "arm64-advsimd" ? 3 : 0;
    var armProof = Path.Combine(capabilities, "ArmFlags.lean");
    WriteResultProof(armProof, armFlags);
    capabilitiesQueue.Add(
        new("Capabilities::ArmFlags()", armProof, Path.Combine(capabilities, "ArmFlags"), Profile: profile),
        () => Console.WriteLine($"PASS AdvSimd.Arm64 follows AdvSimd under {profile}: {armFlags}"));
    var endianProof = Path.Combine(capabilities, "Endian.lean");
    WriteResultProof(endianProof, 1);
    capabilitiesQueue.Add(
        new("Capabilities::Endian()", endianProof, Path.Combine(capabilities, "Endian"), Profile: profile),
        () => Console.WriteLine($"PASS BitConverter.IsLittleEndian prunes the big-endian branch under {profile}"));
}
// x64-v4 excludes VBMI; a custom v4 profile that declares it reads both getters as true.
var vbmiProfile = Path.Combine(output, "x64-v4-vbmi.json");
var vbmiNode = JsonSerializer.SerializeToNode(SelectProfile("x64-v4"), jsonOptions)!;
vbmiNode["name"] = "x64-v4-vbmi";
vbmiNode["avx512Vbmi"] = true;
File.WriteAllText(vbmiProfile, vbmiNode.ToJsonString());
foreach (var (profile, label, vbmiFlags) in new[]
{
    ("scalar", "scalar", 0), ("x64-v3", "x64-v3", 0), ("x64-v4", "x64-v4", 0), ("arm64-advsimd", "arm64-advsimd", 0),
    ($"@{vbmiProfile}", "x64-v4-vbmi", 3)
})
{
    var vbmiFolder = Path.Combine(output, $"Vbmi-{label}");
    Directory.CreateDirectory(vbmiFolder);
    var vbmiProof = Path.Combine(vbmiFolder, "VbmiFlags.lean");
    WriteResultProof(vbmiProof, vbmiFlags);
    capabilitiesQueue.Add(
        new("Capabilities::VbmiFlags()", vbmiProof, Path.Combine(vbmiFolder, "VbmiFlags"), Profile: profile),
        () => Console.WriteLine($"PASS Avx512Vbmi.VL follows Avx512Vbmi under {label}: {vbmiFlags}"));
}
// The unmodeled VBMI body is pruned under x64-v4 and blocks extraction when VBMI is declared.
foreach (var (profile, label) in new[] { ("x64-v4", "x64-v4"), ($"@{vbmiProfile}", "x64-v4-vbmi") })
{
    var result = Execute(Extract("extract", assembly, "Examples", "Capabilities::VbmiCount(ulong)",
        Path.Combine(output, $"VbmiCount-{label}"), profile));
    var blocked = result.Output.Contains("External managed dependency", StringComparison.Ordinal) &&
        result.Output.Contains("Avx512Vbmi/VL::PermuteVar32x8", StringComparison.Ordinal);
    if (label == "x64-v4-vbmi" ? result.Code == 0 || !blocked : result.Code != 0)
        throw new InvalidOperationException($"Avx512Vbmi.VL branch selection failed under {label}:\n{result.Output}");
    Console.WriteLine($"PASS Avx512Vbmi.VL selects the {(blocked ? "rejected VBMI" : "portable")} body under {label}");
}
var vbmi2 = Execute(Extract("extract", assembly, "Examples", "Capabilities::Vbmi2()",
    Path.Combine(output, "Unclassified-Vbmi2"), $"@{vbmiProfile}"));
if (vbmi2.Code == 0 || !vbmi2.Output.Contains(
        "Unclassified feature getter: System.Boolean System.Runtime.Intrinsics.X86.Avx512Vbmi2/VL::get_IsSupported()",
        StringComparison.Ordinal))
    throw new InvalidOperationException($"Avx512Vbmi2.VL getter was classified:\n{vbmi2.Output}");
Console.WriteLine("PASS unmeasured AVX-512 getter rejected: Avx512Vbmi2/VL");
// No x86-64 level includes AES, so only custom profiles declare it; each architecture's getters read its own flag.
string CustomProfile(string baseName, string name, string flag)
{
    var node = JsonSerializer.SerializeToNode(SelectProfile(baseName), jsonOptions)!;
    node["name"] = name;
    node[flag] = true;
    var path = Path.Combine(output, $"{name}.json");
    File.WriteAllText(path, node.ToJsonString());
    return path;
}
var aesProfile = CustomProfile("x64-v4", "x64-v4-aes", "aes");
var armAesProfile = CustomProfile("arm64-advsimd", "arm64-advsimd-aes", "armAes");
foreach (var (profile, label, aesFlags) in new[]
{
    ("scalar", "scalar", 0), ("x64-v4", "x64-v4", 0), ("arm64-advsimd", "arm64-advsimd", 0),
    ($"@{aesProfile}", "x64-v4-aes", 3), ($"@{armAesProfile}", "arm64-advsimd-aes", 12)
})
{
    var aesFolder = Path.Combine(output, $"Aes-{label}");
    Directory.CreateDirectory(aesFolder);
    var aesProof = Path.Combine(aesFolder, "AesFlags.lean");
    WriteResultProof(aesProof, aesFlags);
    capabilitiesQueue.Add(
        new("Capabilities::AesFlags()", aesProof, Path.Combine(aesFolder, "AesFlags"), Profile: profile),
        () => Console.WriteLine($"PASS Aes getters follow their architecture's flag under {label}: {aesFlags}"));
}
var armSha3Profile = CustomProfile("arm64-advsimd", "arm64-advsimd-sha3", "armSha3");
foreach (var (profile, label, sha3Flags) in new[]
{
    ("scalar", "scalar", 0), ("x64-v4", "x64-v4", 0), ("arm64-advsimd", "arm64-advsimd", 0),
    ($"@{armAesProfile}", "arm64-advsimd-aes", 0), ($"@{armSha3Profile}", "arm64-advsimd-sha3", 3)
})
{
    var sha3Folder = Path.Combine(output, $"Sha3-{label}");
    Directory.CreateDirectory(sha3Folder);
    var sha3Proof = Path.Combine(sha3Folder, "Sha3Flags.lean");
    WriteResultProof(sha3Proof, sha3Flags);
    capabilitiesQueue.Add(
        new("Capabilities::Sha3Flags()", sha3Proof, Path.Combine(sha3Folder, "Sha3Flags"), Profile: profile),
        () => Console.WriteLine($"PASS Sha3 getters follow the armSha3 flag under {label}: {sha3Flags}"));
}
var carryless = Execute(Extract("extract", assembly, "Examples", "Capabilities::CarrylessMultiply()",
    Path.Combine(output, "Unclassified-Pclmulqdq"), $"@{aesProfile}"));
if (carryless.Code == 0 || !carryless.Output.Contains(
        "Unclassified feature getter: System.Boolean System.Runtime.Intrinsics.X86.Pclmulqdq::get_IsSupported()",
        StringComparison.Ordinal))
    throw new InvalidOperationException($"Pclmulqdq getter was classified:\n{carryless.Output}");
Console.WriteLine("PASS getter outside the modeled AES calls rejected: Pclmulqdq");
// Built-ins leave Vector512 off, scalar included; a custom v4 profile that declares it reads it as true.
var vector512Profile = CustomProfile("x64-v4", "x64-v4-vector512", "vector512Accelerated");
foreach (var (profile, label, widths) in new[]
{
    ("scalar", "scalar", 0), ("x64-sse42", "x64-sse42", 0), ("x64-v3", "x64-v3", 1), ("x64-v4", "x64-v4", 1),
    ("arm64-advsimd", "arm64-advsimd", 0), ($"@{vector512Profile}", "x64-v4-vector512", 3)
})
{
    var widthFolder = Path.Combine(output, $"VectorWidths-{label}");
    Directory.CreateDirectory(widthFolder);
    var widthProof = Path.Combine(widthFolder, "VectorWidths.lean");
    WriteResultProof(widthProof, widths);
    capabilitiesQueue.Add(
        new("Capabilities::VectorWidths()", widthProof, Path.Combine(widthFolder, "VectorWidths"), Profile: profile),
        () => Console.WriteLine($"PASS Vector256 and Vector512 acceleration fold under {label}: {widths}"));
}
// The unmodeled ARM64 body is pruned without AdvSimd and blocks extraction with it.
foreach (var profile in new[] { "scalar", "x64-v4", "arm64-advsimd" })
{
    var result = Execute(Extract("extract", assembly, "Examples", "Capabilities::ArmCount(ulong)",
        Path.Combine(output, "ArmCount-" + profile), profile));
    var blocked = result.Output.Contains("External managed dependency", StringComparison.Ordinal) &&
        result.Output.Contains("ArmBase/Arm64::LeadingSignCount", StringComparison.Ordinal);
    if (profile == "arm64-advsimd" ? result.Code == 0 || !blocked : result.Code != 0)
        throw new InvalidOperationException($"AdvSimd.Arm64 branch selection failed under {profile}:\n{result.Output}");
    var body = blocked ? "rejected ARM64" : "portable";
    Console.WriteLine($"PASS AdvSimd.Arm64 selects the {body} body under {profile}");
}
foreach (var (method, owner) in new[] { ("Crc64", "Crc32/Arm64"), ("Rdm64", "Rdm/Arm64") })
{
    var result = Execute(Extract("extract", assembly, "Examples", $"Capabilities::{method}()",
        Path.Combine(output, "Unclassified-" + method), "arm64-advsimd"));
    if (result.Code == 0 || !result.Output.Contains(
            $"Unclassified feature getter: System.Boolean System.Runtime.Intrinsics.Arm.{owner}::get_IsSupported()",
            StringComparison.Ordinal))
        throw new InvalidOperationException($"Nested ARM64 getter was classified: {owner}\n{result.Output}");
    Console.WriteLine("PASS unmeasured nested ARM64 getter rejected: " + owner);
}
var referenceQueryFolder = Path.Combine(output, "ReferenceQuery");
Directory.CreateDirectory(referenceQueryFolder);
var referenceQueryProof = Path.Combine(referenceQueryFolder, "Proof.lean");
var referenceResult = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.Capabilities")!
    .GetMethod("ReferenceFree")!.Invoke(null, null);
if (!Equals(referenceResult, 73)) throw new InvalidOperationException("Unexpected CLR reference-content result");
WriteResultProof(referenceQueryProof, 73);
capabilitiesQueue.Add(new("Capabilities::ReferenceFree()", referenceQueryProof,
    Path.Combine(referenceQueryFolder, "Verified")),
    () => Console.WriteLine("PASS validated reference-free queries and pruned unsupported branch"));
capabilitiesQueue.Flush();
var referenceQuerySource = File.ReadAllText(Path.Combine(referenceQueryFolder, "Verified", "Extracted.lean"));
var queryControls = new GeneratedEvidence(Path.Combine(output, "ReferenceQueryControls"));
foreach (var obligation in new[] { featureObligation, "method0_models_validated" })
{
    var narrowed = NarrowEvidence(referenceQuerySource, obligation);
    var controlPath = Path.Combine(output, obligation + "-reference-query.lean");
    File.WriteAllText(controlPath, narrowed);
    queryControls.Add(controlPath, "PASS exact reference-content control: " + obligation, obligation);
    var answer = ForgeDecodedInstruction(referenceQuerySource, 0, 0, "fun _ => .ldc_i4 1");
    var answerPath = Path.Combine(output, $"{obligation}-wrong-reference-answer.lean");
    File.WriteAllText(answerPath, NarrowEvidence(answer, obligation));
    rejected.Add(answerPath, $"PASS wrong reference-content answer rejected by {obligation}",
        obligation == featureObligation ? "FeatureFlowValid" : "RuntimeModelsAgree");
    foreach (var (name, pc, update) in new[]
    {
        ("scope", 0, """method.owner := .atom "forged" "System.Runtime.CompilerServices.RuntimeHelpers" .classType """),
        ("byref", 0, "typeArguments := site.typeArguments.map Extraction.TypeExpr.byref"),
        ("layout", 6, """
            typeArguments := site.typeArguments.map (fun | .aggregate _ i => .aggregate "forged" i | t => t)
            """),
        ("signature", 0, "parameterCount := 1")
    })
    {
        var code = $$"""
            modify {{pc}} (fun raw => match raw.operand with
              | .call site => { raw with operand := .call { site with {{update}} } }
              | _ => raw)
            """;
        var changed = ForgeClosedCode(referenceQuerySource, 0, code);
        var forged = Path.Combine(output, $"{obligation}-reference-query-{name}.lean");
        File.WriteAllText(forged, NarrowEvidence(changed, obligation));
        rejected.Add(forged, $"PASS {name} forgery rejected by {obligation}",
            obligation == featureObligation ? "FeatureFlowValid" : "RuntimeModelsAgree");
    }
}
queryControls.Check(replay: false);
// A cached type validation belongs to its module and architecture within this request.
using (var pinned = new PinnedMetadata(profileType.Assembly, assembly))
using (var scope = (IDisposable)profileType.Assembly.GetType("Nethermind.LeanCIL.EnumTypes", true)!
    .GetMethod("BeginScope", BindingFlags.Static | BindingFlags.NonPublic)!.Invoke(null, null)!)
{
    var module = pinned.Module;
    var validate = profileType.Assembly.GetType("Nethermind.LeanCIL.ReferenceQueries", true)!
        .GetMethod("Constant", BindingFlags.Static | BindingFlags.NonPublic)!;
    var method = module.Types.Single(type => type.FullName == "Examples.Capabilities")
        .Methods.Single(method => method.Name == "ReferenceFree");
    var validQuery = method.Body.Instructions.Select(instruction => instruction.Operand)
        .OfType<GenericInstanceMethod>().Single(call => call.GenericArguments[0].Name == "EnumRecord");
    if (!Equals(validate.Invoke(null, [validQuery, "scalar"]), 0) ||
        !Equals(validate.Invoke(null, [validQuery, "scalar"]), 0))
        throw new InvalidOperationException("Reference-content cache control failed");
    using var foreign = new PinnedMetadata(profileType.Assembly, assembly);
    var foreignMethod = foreign.Module.GetType("Examples.Capabilities")
        .Methods.Single(candidate => candidate.Name == "ReferenceFree");
    var foreignQuery = foreignMethod.Body.Instructions.Select(instruction => instruction.Operand)
        .OfType<GenericInstanceMethod>().Single(call => call.GenericArguments[0].Name == "EnumRecord");
    foreignQuery.GenericArguments.Clear();
    foreignQuery.GenericArguments.Add(validQuery.GenericArguments[0]);
    try
    {
        _ = validate.Invoke(null, [foreignQuery, "scalar"]);
        throw new InvalidOperationException("Reference-content cache crossed module contexts");
    }
    catch (TargetInvocationException exception) when (exception.InnerException is InvalidDataException invalidQuery &&
        invalidQuery.Message.Contains("Unsupported reference-content query type", StringComparison.Ordinal)) { }
    Console.WriteLine("PASS reference-content cache retains module context");
}
foreach (var mutation in new[] { "span", "byref", "pointer", "class", "float", "reference-field", "scope" })
{
    using var module = ModuleDefinition.ReadModule(assembly);
    var method = module.Types.Single(type => type.FullName == "Examples.Capabilities")
        .Methods.Single(method => method.Name == "ReferenceFree");
    var query = (GenericInstanceMethod)method.Body.Instructions
        .First(instruction => instruction.Operand is GenericInstanceMethod call &&
            call.Name == "IsReferenceOrContainsReferences").Operand;
    var integer = query.GenericArguments[0];
    var diagnostic = "Unsupported reference-content query type";
    switch (mutation)
    {
        case "span":
            var span = new GenericInstanceType(new TypeReference("System", "Span`1", module, integer.Scope, true));
            span.GenericArguments.Add(integer);
            query.GenericArguments[0] = span;
            break;
        case "byref": query.GenericArguments[0] = new ByReferenceType(integer); break;
        case "pointer": query.GenericArguments[0] = new PointerType(integer); break;
        case "class": query.GenericArguments[0] = module.TypeSystem.Object; break;
        case "float": query.GenericArguments[0] = module.TypeSystem.Single; break;
        case "reference-field":
            var record = module.Types.Single(type => type.FullName == "Examples.EnumRecord");
            record.Fields[0].FieldType = module.TypeSystem.Object;
            query.GenericArguments[0] = record;
            diagnostic = "Unsupported field type";
            break;
        case "scope":
            var forgedQueryScope = new AssemblyNameReference("Forged", new Version(10, 0));
            module.AssemblyReferences.Add(forgedQueryScope);
            query.ElementMethod.DeclaringType.Scope = forgedQueryScope;
            diagnostic = "Unsupported reference-content query signature";
            break;
    }
    var modified = Path.Combine(referenceQueryFolder, mutation + ".dll");
    module.Write(modified);
    var result = Execute(Extract("extract", modified, "Examples", "Capabilities::ReferenceFree()",
        Path.Combine(referenceQueryFolder, mutation)));
    if (result.Code == 0 || !result.Output.Contains(diagnostic, StringComparison.Ordinal))
        throw new InvalidOperationException("Unsupported query failed for the wrong reason: " + mutation +
            "\n" + result.Output);
    Console.WriteLine("PASS unsupported reference-content query rejected: " + mutation);
}
foreach (var mutation in new[] { "missing-switch-target", "switch-tail-interior", "branch-tail-interior" })
{
    using var module = ModuleDefinition.ReadModule(assembly);
    var method = module.Types.Single(type => type.FullName == "Examples.Capabilities")
        .Methods.Single(method => method.Name == "Platform");
    var instructions = method.Body.Instructions;
    var table = (Instruction[])instructions.Single(instruction => instruction.OpCode.Code == Code.Switch).Operand;
    var tailCall = Instruction.Create(OpCodes.Call, method);
    instructions.Add(Instruction.Create(OpCodes.Tail));
    instructions.Add(tailCall);
    instructions.Add(Instruction.Create(OpCodes.Ret));
    if (mutation == "branch-tail-interior")
    {
        var branch = instructions.First(instruction => instruction.OpCode.Code is Code.Bne_Un or Code.Bne_Un_S);
        branch.OpCode = OpCodes.Bne_Un;
        branch.Operand = tailCall;
    }
    else
    {
        var missing = Instruction.Create(OpCodes.Nop);
        missing.Offset = int.MaxValue;
        table[1] = mutation == "missing-switch-target" ? missing : tailCall;
    }
    var mutatedAssembly = Path.Combine(output, mutation + ".dll");
    module.Write(mutatedAssembly);
    var result = Execute(Extract("extract", mutatedAssembly, "Examples", "Capabilities::Platform()",
        Path.Combine(output, mutation)));
    var diagnostic = mutation == "missing-switch-target" ? "Malformed switch targets"
        : "Branch enters the instruction after a prefix";
    if (result.Code == 0 || !result.Output.Contains(diagnostic, StringComparison.Ordinal))
        throw new InvalidOperationException("Invalid unselected target accepted: " + mutation + "\n" + result.Output);
    Console.WriteLine("PASS invalid unselected control-flow target rejected: " + mutation);
}
var platformSource = File.ReadAllText(Path.Combine(output, "Capabilities-scalar", "Platform", "Extracted.lean"));
var platformControls = new GeneratedEvidence(Path.Combine(output, "PlatformControls"));
foreach (var (obligation, diagnostic) in new[]
{
    ("method0_features_validated", "FeatureFlowValid"), ("method0_scalars_validated", "ScalarFlowValid")
})
{
    var narrowed = NarrowEvidence(platformSource, obligation);
    var controlPath = Path.Combine(output, obligation + "-platform.lean");
    File.WriteAllText(controlPath, narrowed);
    platformControls.Add(controlPath, "PASS exact platform constant control: " + diagnostic, obligation);
    var forged = Path.Combine(output, obligation + "-wrong-platform.lean");
    var changed = ForgeDecodedInstruction(platformSource, 0, 0, "fun _ => .ldc_i4 4");
    File.WriteAllText(forged, NarrowEvidence(changed, obligation));
    rejected.Add(forged, "PASS exact platform constant rejection: " + diagnostic, diagnostic);
}
platformControls.Check(replay: false);
// Lean binds the raw endianness load to System.Runtime's BitConverter Boolean and the value 1.
var endianSource = File.ReadAllText(Path.Combine(output, "Capabilities-scalar", "Endian", "Extracted.lean"));
var endianControls = new GeneratedEvidence(Path.Combine(output, "EndianControls"));
const string endianOwner = ".atom Extraction.runtimeScope \"System.BitConverter\" .classType";
foreach (var (obligation, diagnostic) in new[]
{
    (featureObligation, "FeatureFlowValid"), ("method0_scalars_validated", "ScalarFlowValid")
})
{
    var narrowed = NarrowEvidence(endianSource, obligation);
    var controlPath = Path.Combine(output, obligation + "-endian.lean");
    File.WriteAllText(controlPath, narrowed);
    endianControls.Add(controlPath, "PASS exact endianness constant control: " + diagnostic, obligation);
    var changedValue = ForgeDecodedInstruction(endianSource, 0, 0, "fun _ => .ldc_i4 0");
    var forgedValue = Path.Combine(output, obligation + "-wrong-endian.lean");
    File.WriteAllText(forgedValue, NarrowEvidence(changedValue, obligation));
    rejected.Add(forgedValue, "PASS endianness constant value rejection: " + diagnostic, diagnostic);
    if (!narrowed.Contains(endianOwner, StringComparison.Ordinal))
        throw new InvalidOperationException("Missing endianness owner");
    var forgedOwner = Path.Combine(output, obligation + "-forged-endian-owner.lean");
    var changedOwner = ForgeClosedCode(endianSource, 0, """
        modify 0 (fun raw => match raw.operand with
          | .field _ index type name isStatic =>
            { raw with operand := .field (.atom "forged" "System.BitConverter" .classType) index type name isStatic }
          | _ => raw)
        """);
    File.WriteAllText(forgedOwner, NarrowEvidence(changedOwner, obligation));
    rejected.Add(forgedOwner, "PASS endianness owner forgery rejection: " + diagnostic, diagnostic);
}
endianControls.Check(replay: false);

var refusedOwner = Path.Combine(output, "forged-endian-decoder.lean");
var refusedEndian = ForgeDecodedOriginal(endianSource, 0, endianOwner,
    ".atom \"forged\" \"System.BitConverter\" .classType");
File.WriteAllText(refusedOwner, NarrowEvidence(refusedEndian, featureObligation));
rejected.Add(refusedOwner, "PASS forged endianness owner refuses raw decoding",
    "cil_decoded_method: the decoder gives no method");
foreach (var mutation in new[] { "scope", "field", "module-type" })
{
    using var module = ModuleDefinition.ReadModule(assembly);
    var method = module.Types.Single(type => type.FullName == "Examples.Capabilities")
        .Methods.Single(method => method.Name == "Endian");
    var load = method.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Ldsfld);
    var field = (FieldReference)load.Operand;
    var diagnostic = "Only System.Runtime's static readonly BitConverter.IsLittleEndian is a platform constant";
    switch (mutation)
    {
        case "scope":
            var forgedScope = new AssemblyNameReference("Forged", new Version(10, 0));
            module.AssemblyReferences.Add(forgedScope);
            field.DeclaringType.Scope = forgedScope;
            break;
        case "field":
            load.Operand = new FieldReference("IsBigEndian", field.FieldType, field.DeclaringType);
            diagnostic = "Only static readonly integer, enum or reference-free struct fields of pinned assemblies";
            break;
        case "module-type":
            const Mono.Cecil.TypeAttributes staticClass = Mono.Cecil.TypeAttributes.Public |
                Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed;
            const Mono.Cecil.FieldAttributes readonlyStatic = Mono.Cecil.FieldAttributes.Public |
                Mono.Cecil.FieldAttributes.Static | Mono.Cecil.FieldAttributes.InitOnly;
            var forged = new TypeDefinition("System", "BitConverter", staticClass, module.TypeSystem.Object);
            var forgedField = new FieldDefinition("IsLittleEndian", readonlyStatic, module.TypeSystem.Boolean);
            forged.Fields.Add(forgedField);
            module.Types.Add(forged);
            load.Operand = forgedField;
            break;
    }
    var modified = Path.Combine(output, "endian-" + mutation + ".dll");
    module.Write(modified);
    var result = Execute(Extract("extract", modified, "Examples", "Capabilities::Endian()",
        Path.Combine(output, "endian-" + mutation)));
    if (result.Code == 0 || !result.Output.Contains("Unsupported static field load", StringComparison.Ordinal) ||
        !result.Output.Contains(diagnostic, StringComparison.Ordinal))
        throw new InvalidOperationException(
            "Endianness lookalike accepted or misreported: " + mutation + "\n" + result.Output);
    Console.WriteLine("PASS endianness lookalike rejected: " + mutation);
}
foreach (var (name, pattern, replacement) in new[]
{
    ("branch", ".bne_un target", ".beq target"), ("signedness", ".cgt", ".cgt_un"),
    ("unsigned-comparison", ".clt_un", ".clt")
})
{
    var update = $"code := method.code.map (fun | {pattern} => {replacement} | op => op)";
    var changed = ForgeDecodedMethod(platformSource, 0, update);
    var forged = Path.Combine(output, $"wrong-comparison-{name}.lean");
    File.WriteAllText(forged, NarrowEvidence(changed, featureObligation));
    rejected.Add(forged, $"PASS exact constant comparison rejection for {name}", "FeatureFlowValid");
}
rejected.Check();
var scalarCapabilities = Path.Combine(output, "Capabilities-scalar");
verification.Verify(assembly, "Examples", "Capabilities::Flags()", Path.Combine(scalarCapabilities, "Proof.lean"),
    Path.Combine(scalarCapabilities, "Verified"), check: true);
var wrongProfileRejected = false;
try
{
    verification.Verify(assembly, "Examples", "Capabilities::Flags()", Path.Combine(scalarCapabilities, "Proof.lean"),
        Path.Combine(scalarCapabilities, "Verified"), "x64-v3", check: true);
}
catch (InvalidOperationException error) when (
    error.Message.Contains("differs from regenerated CIL", StringComparison.Ordinal))
{
    wrongProfileRejected = true;
}
if (!wrongProfileRejected) throw new InvalidOperationException("A mixed-profile report accepted the wrong profile");
Console.WriteLine("PASS mixed-profile batch report preserves its extraction profile");
// A custom profile names the rule it breaks.
var noBase = Path.Combine(output, "bmi2-without-x86base.json");
File.WriteAllText(noBase, """
    { "name": "bmi2-only", "architecture": "x64", "nativeWidth": 64, "littleEndian": true, "advSimd": false, "sse2": false,
      "ssse3": false, "sse42": false, "avx": false, "avx2": false, "avx512F": false, "avx512FVL": false, "bmi1": false,
      "sse41": false, "avx512DQ": false, "avx512DQVL": false, "bmi2": true, "armBase64": false, "vector256Accelerated": false,
      "x86Base64": false, "vector128Accelerated": false, "avx512Vbmi": false, "aes": false, "armAes": false,
      "armSha3": false, "vector512Accelerated": false }
    """);
var invalid = Execute(Extract("extract", assembly, "Examples", "Capabilities::Flags()", Path.Combine(output, "Reject-profile"), "@" + noBase));
if (invalid.Code == 0 || !invalid.Output.Contains("bmi2-only: x86 ISA flags require x86Base64"))
    throw new InvalidOperationException("Profile without X86Base64 was not rejected by name: " + invalid.Output);
Console.WriteLine("PASS x86 ISA flags without X86Base64 rejected with the rule");
var badFields = Path.Combine(output, "bad-fields.json");
File.WriteAllText(badFields, File.ReadAllText(noBase)
    .Replace("\"armSha3\"", "\"ArmSha3\"")
    .Replace("\"vector512Accelerated\"", "\"armAes\": false, \"extra\""));
var rejectedFields = Execute(Extract("extract", assembly, "Examples", "Capabilities::Flags()",
    Path.Combine(output, "Reject-fields"), "@" + badFields));
if (rejectedFields.Code == 0 || !rejectedFields.Output.Contains(badFields) ||
    !rejectedFields.Output.Contains("missing fields: armSha3, vector512Accelerated") ||
    !rejectedFields.Output.Contains("unknown fields: ArmSha3, extra") ||
    !rejectedFields.Output.Contains("duplicate fields: armAes"))
    throw new InvalidOperationException("Incomplete profile field diagnostic: " + rejectedFields.Output);
Console.WriteLine("PASS custom profile names the file and every missing, unknown and duplicate field");
Console.WriteLine("PASS raw feature analysis, join/backedge weakening, local eligibility, switches and emitted-code binding");

static partial class FeatureLayoutPattern
{
    [GeneratedRegex(@"(?m)^(def method0FeatureStates : Extraction.FeatureCertificate := )([^\r\n]+)")]
    internal static partial Regex FeatureStates { get; }

}
