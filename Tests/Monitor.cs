#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;

var fixture = At("Examples/Monitor");
var assembly = Path.Combine(fixture, "bin/Monitor.dll");
Run(["dotnet", "build", Path.Combine(fixture, "Monitor.csproj"), "-c", "Release"]);
Run(["dotnet", "build", At("Extractor"), "-c", "Release"]);
var methods = new[] { "TryEnter", "Complete", "Fail", "Close", "Wait" };
var outputs = new List<string>();
foreach (var method in methods)
{
    var output = At("artifacts/Monitor/" + method);
    Run(["dotnet", ExtractorPath, "extract", assembly, $"VeilKindExample.RundownClient::{method}()",
        output, "--external-effects", Path.Combine(fixture, "external-effects.json")]);
    Run(["dotnet", ExtractorPath, "check", output]);
    outputs.Add(output);
}
Console.WriteLine("PASS all five unchanged rundown methods extract and recheck with explicit Monitor effects");

var refused = Execute(["dotnet", ExtractorPath, "extract", assembly,
    "VeilKindExample.RundownClient::TryEnter()", At("artifacts/Monitor/DefaultRefusal")]);
if (refused.Code != 1 || !refused.Output.Contains("Unsupported type: System.Object", StringComparison.Ordinal))
    throw new InvalidOperationException("Ordinary extraction must refuse undeclared Monitor effects.");
Console.WriteLine("PASS ordinary extraction still refuses the unsupported lock handle");

var original = File.ReadAllBytes(Path.Combine(fixture, "external-effects.json"));
var changed = At("artifacts/Monitor/changed-effects.json");
using (var descriptor = JsonDocument.Parse(original))
{
    File.WriteAllText(changed, JsonSerializer.Serialize(new {
        schema = 1, opaqueTypes = new[] { "System.Object" },
        calls = descriptor.RootElement.GetProperty("calls").EnumerateArray().Select(call => new {
            assembly = call.GetProperty("assembly").GetString(),
            signature = call.GetProperty("signature").GetString()!.Replace(
                "::Enter(System.Object,System.Boolean&)", "::Enter(System.Object)", StringComparison.Ordinal)
        }).ToArray()
    }));
}
var missing = Execute(["dotnet", ExtractorPath, "extract", assembly,
    "VeilKindExample.RundownClient::TryEnter()", At("artifacts/Monitor/MissingSignature"),
    "--external-effects", changed]);
if (missing.Code != 1 || !missing.Output.Contains(
    "Rejected external call: System.Void System.Threading.Monitor::Enter(System.Object,System.Boolean&)",
    StringComparison.Ordinal))
    throw new InvalidOperationException("An external effect of another signature must not admit this call.");
Console.WriteLine("PASS another Monitor overload cannot substitute for the compiled call");

var noReturnDescriptor = At("artifacts/Monitor/no-return-effects.json");
using (var descriptor = JsonDocument.Parse(original))
    File.WriteAllText(noReturnDescriptor, JsonSerializer.Serialize(new {
        schema = 1, opaqueTypes = new[] { "System.Object" },
        calls = descriptor.RootElement.GetProperty("calls").EnumerateArray().Select(call => new {
            assembly = call.GetProperty("assembly").GetString(),
            signature = call.GetProperty("signature").GetString()!.Split(' ', 2)[1]
        }).ToArray()
    }));
var noReturn = Execute(["dotnet", ExtractorPath, "extract", assembly,
    "VeilKindExample.RundownClient::TryEnter()", At("artifacts/Monitor/MissingReturn"),
    "--external-effects", noReturnDescriptor]);
if (noReturn.Code != 1 || !noReturn.Output.Contains("full signature including its return type",
        StringComparison.Ordinal))
    throw new InvalidOperationException("Manifest effects must retain exact return-type selection.");
Console.WriteLine("PASS return-type-free CLI selectors cannot weaken effect-manifest signatures");

var driftDescriptor = At("artifacts/Monitor/drift-effects.json");
File.WriteAllBytes(driftDescriptor, original);
var driftOutput = At("artifacts/Monitor/DescriptorDrift");
Run(["dotnet", ExtractorPath, "extract", assembly, "VeilKindExample.RundownClient::Wait()",
    driftOutput, "--external-effects", driftDescriptor]);
File.AppendAllText(driftDescriptor, "\n");
var drift = Execute(["dotnet", ExtractorPath, "check", driftOutput]);
if (drift.Code != 1 || !drift.Output.Contains(
    "External-effects manifest changed since extraction.", StringComparison.Ordinal))
    throw new InvalidOperationException("Recheck must reject external descriptor drift.");
Console.WriteLine("PASS changing the descriptor invalidates extraction replay");

var unusedEffects = Execute(["dotnet", ExtractorPath, "extract", assembly,
    "ExternalExample.AtomicCell::Address()", At("artifacts/Monitor/UnusedEffectAddress"),
    "--external-effects", Path.Combine(fixture, "atomic-effects.json")]);
if (unusedEffects.Code != 1 || !unusedEffects.Output.Contains("Unsupported field address", StringComparison.Ordinal))
    throw new InvalidOperationException("Unused effect selections must not admit scalar class-field addresses.");
Console.WriteLine("PASS symbolic field admission requires an actually reached effect binding");

var ordinaryCopy = At("artifacts/Monitor/OrdinaryObjectCopy");
var unusedCopy = At("artifacts/Monitor/UnusedSelectionObjectCopy");
Run(["dotnet", ExtractorPath, "extract", assembly,
    "ExternalExample.ObjectCell::CopyFrom(ExternalExample.ObjectCell)", ordinaryCopy]);
Run(["dotnet", ExtractorPath, "extract", assembly,
    "ExternalExample.ObjectCell::CopyFrom(ExternalExample.ObjectCell)", unusedCopy,
    "--external-effects", Path.Combine(fixture, "external-effects.json")]);
Run(["dotnet", ExtractorPath, "check", ordinaryCopy]);
Run(["dotnet", ExtractorPath, "check", unusedCopy]);
if (File.ReadAllText(Path.Combine(ordinaryCopy, "Extracted.lean")) !=
    File.ReadAllText(Path.Combine(unusedCopy, "Extracted.lean")))
    throw new InvalidOperationException("Unused effect selections changed ordinary object-field classification.");
var unusedObject = Execute(["dotnet", ExtractorPath, "extract", assembly,
    "ExternalExample.ObjectCell::Read()", At("artifacts/Monitor/UnusedSelectionObjectRead"),
    "--external-effects", Path.Combine(fixture, "external-effects.json")]);
if (unusedObject.Code != 1 || !unusedObject.Output.Contains("reached effect binding", StringComparison.Ordinal))
    throw new InvalidOperationException("Unused effect selections admitted an opaque runtime Object value.");
Console.WriteLine("PASS unused effect selections preserve ordinary object fields and reject external-only values");

using var verification = new Program();
string Proof(string output, string control, bool lockSafety = true)
{
    var proof = Path.Combine(output, "Proof.lean");
    File.WriteAllText(proof, "import Extracted\nimport CIL.Safety.ExternalExecution\n" +
        File.ReadAllText(Path.Combine(fixture, "MonitorModel.lean")) + "\n" +
        (lockSafety ? File.ReadAllText(Path.Combine(fixture, "LockSafety.lean")) + "\n" : "") +
        File.ReadAllText(Path.Combine(fixture, "GateMemory.lean")) + "\n" +
        File.ReadAllText(Path.Combine(fixture, control + ".lean")));
    return proof;
}
foreach (var (method, output) in methods.Zip(outputs))
{
    var proof = Proof(output, method);
    verification.Verify(assembly, "Monitor", $"VeilKindExample.RundownClient::{method}()", proof,
        output, theorem: "RundownProof.correctness", existingArtifacts: true);
}
Console.WriteLine("PASS original CIL methods compose with the explicitly assumed Monitor model");

var mutantRoot = At("artifacts/Monitor/MissingRelease");
Directory.CreateDirectory(mutantRoot);
var mutantAssembly = Path.Combine(mutantRoot, "Monitor.dll");
using (var module = ModuleDefinition.ReadModule(new MemoryStream(File.ReadAllBytes(assembly))))
{
    var admission = module.Types.Single(type => type.FullName == "VeilKindExample.RundownClient")
        .Methods.Single(method => method.Name == "TryEnter");
    var release = admission.Body.Instructions.Single(instruction =>
        instruction.OpCode == OpCodes.Call && instruction.Operand is MethodReference method &&
        method.FullName == "System.Void System.Threading.Monitor::Exit(System.Object)");
    release.OpCode = OpCodes.Pop;
    release.Operand = null;
    module.Write(mutantAssembly);
}
var mutantOutput = Path.Combine(mutantRoot, "extracted");
Run(["dotnet", ExtractorPath, "extract", mutantAssembly, "VeilKindExample.RundownClient::TryEnter()",
    mutantOutput, "--external-effects", Path.Combine(fixture, "external-effects.json")]);
Run(["dotnet", ExtractorPath, "check", mutantOutput]);
verification.Verify(mutantAssembly, "Monitor", "VeilKindExample.RundownClient::TryEnter()",
    Proof(mutantOutput, "MissingRelease", lockSafety: false), mutantOutput,
    theorem: "RundownProof.correctness", existingArtifacts: true);
Console.WriteLine("PASS removing Exit still extracts, but provably violates the original release expectation");

var surface = new List<(string Selector, string[] Parameters, string ReturnType, string Assembly, string Signature)>();
using (var module = ModuleDefinition.ReadModule(new MemoryStream(File.ReadAllBytes(assembly))))
{
    foreach (var method in module.Types.Single(type => type.FullName == "MonitorExample.MonitorCalls")
        .Methods.Where(method => method.IsPublic && method.IsStatic))
    {
        var call = (MethodReference)method.Body.Instructions.Single(instruction =>
            instruction.OpCode == OpCodes.Call && instruction.Operand is MethodReference member &&
            member.DeclaringType.FullName == "System.Threading.Monitor").Operand;
        var parameters = method.Parameters.Select(parameter => parameter.ParameterType.FullName).ToArray();
        surface.Add(($"MonitorExample.MonitorCalls::{method.Name}({string.Join(',', parameters)})",
            parameters, method.ReturnType.FullName,
            ((AssemblyNameReference)call.DeclaringType.Scope).FullName, call.FullName));
    }
}
var runtimeMethods = typeof(System.Threading.Monitor).GetMethods(
    System.Reflection.BindingFlags.Public | System.Reflection.BindingFlags.Static |
    System.Reflection.BindingFlags.DeclaredOnly).Where(method =>
        method.GetParameters().All(parameter => parameter.ParameterType != typeof(TimeSpan)))
    .Select(method => $"{method.ReturnType.FullName} {method.DeclaringType!.FullName}::{method.Name}" +
        $"({string.Join(',', method.GetParameters().Select(parameter => parameter.ParameterType.FullName))})")
    .ToHashSet(StringComparer.Ordinal);
if (!runtimeMethods.SetEquals(surface.Select(method => method.Signature)))
    throw new InvalidOperationException("The primitive Monitor fixture does not cover the public runtime surface.");
var surfaceDescriptor = At("artifacts/Monitor/surface-effects.json");
File.WriteAllText(surfaceDescriptor, JsonSerializer.Serialize(new {
    schema = 1, opaqueTypes = new[] { "System.Object" },
    calls = surface.Select(method => new { assembly = method.Assembly, signature = method.Signature })
}));
foreach (var method in surface)
{
    var output = At("artifacts/Monitor/Surface/" + method.Selector.Split("::")[1].Split('(')[0]);
    Run(["dotnet", ExtractorPath, "extract", assembly, method.Selector, output,
        "--external-effects", surfaceDescriptor]);
    Run(["dotnet", ExtractorPath, "check", output]);
    var arguments = string.Join(",\n        ", method.Parameters.Select(type => type switch {
        "System.Object" => ".object (.address ⟨0, 0⟩)",
        "System.Int32" => ".scalar (.i32 17)",
        "System.Boolean" => ".scalar (.i32 1)",
        "System.Boolean&" => ".reference (.address ⟨1, 0⟩)",
        _ => throw new InvalidOperationException("Unsupported probe parameter: " + type)
    }));
    var results = method.ReturnType switch {
        "System.Void" => "",
        "System.Boolean" => ".scalar (.i32 1)",
        "System.Int64" => ".scalar (.i64 1)",
        _ => throw new InvalidOperationException("Unsupported probe return: " + method.ReturnType)
    };
    var proof = Path.Combine(output, "Proof.lean");
    File.WriteAllText(proof, "import Extracted\nimport CIL.Safety.ExternalExecution\n" +
        File.ReadAllText(Path.Combine(fixture, "SurfaceProbe.lean")) +
        "\nnamespace SurfaceProof\n" +
        "/-- The compiled call preserves checked argument and return marshalling. -/\n" +
        $"theorem correctness : observation exercise =\n" +
        $"    some (⟨1, [\n        {arguments}]⟩, [{results}]) := by rfl\n" +
        "#print axioms correctness\nend SurfaceProof\n");
    verification.Verify(assembly, "Monitor", method.Selector, proof, output,
        theorem: "SurfaceProof.correctness", existingArtifacts: true);
}
Console.WriteLine($"PASS all {surface.Count} public primitive Monitor signatures extract and compose externally");

foreach (var (selector, arguments, final) in new[] {
    ("ExternalExample.AtomicCell::Read()", "", 0),
    ("ExternalExample.AtomicCell::ReadFresh()", "", 0),
    ("ExternalExample.AtomicCell::CompareExchange(System.Int32,System.Int32)",
        ".scalar (.i32 9), .scalar (.i32 0)", 9),
    ("ExternalExample.AtomicCell::IncrementIfUnchanged()", "", 1)
})
{
    var output = At("artifacts/Monitor/Atomics/" + selector.Split("::")[1].Split('(')[0]);
    Run(["dotnet", ExtractorPath, "extract", assembly, selector, output,
        "--external-effects", Path.Combine(fixture, "atomic-effects.json")]);
    Run(["dotnet", ExtractorPath, "check", output]);
    var proof = Path.Combine(output, "Proof.lean");
    File.WriteAllText(proof, "import Extracted\nimport CIL.Safety.ExternalExecution\n" +
        File.ReadAllText(Path.Combine(fixture, "AtomicCell.lean")) +
        "\nnamespace AtomicProof\n/-- The selected original CIL uses typed symbolic field atomics. -/\n" +
        $"theorem correctness : observation (execute [{arguments}]) =\n" +
        $"    some ([.scalar (.i32 0)], CIL.Safety.numberBytes {final} 4, 1) := by rfl\n" +
        "#print axioms correctness\nend AtomicProof\n");
    verification.Verify(assembly, "Monitor", selector, proof, output,
        theorem: "AtomicProof.correctness", existingArtifacts: true);
}
Console.WriteLine("PASS typed atomic fields retain identity without exposing model offsets");

var managed = At("artifacts/Monitor/ManagedPrecedence");
Directory.CreateDirectory(Path.Combine(managed, "Lib"));
Directory.CreateDirectory(Path.Combine(managed, "App"));
File.WriteAllText(Path.Combine(managed, "Lib/Library.csproj"),
    "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><TargetFramework>net11.0</TargetFramework>" +
    "</PropertyGroup></Project>");
File.WriteAllText(Path.Combine(managed, "Lib/Library.cs"),
    "public static class ManagedLibrary { public static int Value() => 7; " +
    "public static string Echo(string value) => value; }");
File.WriteAllText(Path.Combine(managed, "App/App.csproj"),
    "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><TargetFramework>net11.0</TargetFramework>" +
    "</PropertyGroup><ItemGroup><ProjectReference Include=\"../Lib/Library.csproj\" /></ItemGroup></Project>");
File.WriteAllText(Path.Combine(managed, "App/Entry.cs"),
    "public static class ManagedEntry { public static int Read() => ManagedLibrary.Value(); " +
    "public static string Echo(string value) => ManagedLibrary.Echo(value); }");
Run(["dotnet", "build", Path.Combine(managed, "App/App.csproj"), "-c", "Release"]);
var library = Path.Combine(managed, "Lib/bin/Library.dll");
var managedAssembly = Path.Combine(managed, "App/bin/App.dll");
var managedDescriptor = Path.Combine(managed, "effects.json");
using (var module = ModuleDefinition.ReadModule(new MemoryStream(File.ReadAllBytes(library))))
    File.WriteAllText(managedDescriptor, JsonSerializer.Serialize(new {
        schema = 1, opaqueTypes = Array.Empty<string>(),
        calls = new[] { new { assembly = module.Assembly.Name.FullName,
            signature = "System.Int32 ManagedLibrary::Value()" } }
    }));
var managedOutput = Path.Combine(managed, "extracted");
Run(["dotnet", ExtractorPath, "extract", managedAssembly, "ManagedEntry::Read()", managedOutput,
    "--reference", library, "--external-effects", managedDescriptor]);
Run(["dotnet", ExtractorPath, "check", managedOutput]);
var managedProof = Path.Combine(managedOutput, "Proof.lean");
File.WriteAllText(managedProof, """
    import Extracted
    import CIL.Safety.Execution
    /-! A pinned managed body takes precedence over a matching external declaration. -/
    namespace ManagedProof
    open CIL.Safety
    /-- The actual managed callee remains linked and runs through the ordinary interpreter. -/
    theorem correctness :
        Extracted.program.length = 2 ∧ Extracted.method0.externalCalls = [] ∧
        (match invoke Extracted.program 16 0 [] Memory.empty with
        | .ok (_, values) => values = [.scalar (.i32 7)]
        | .error _ => False) := by
      exact ⟨rfl, rfl, rfl⟩
    #print axioms correctness
    end ManagedProof
    """);
verification.Verify(managedAssembly, "App", "ManagedEntry::Read()", managedProof, managedOutput,
    theorem: "ManagedProof.correctness", existingArtifacts: true);
Console.WriteLine("PASS pinned managed bodies retain precedence over external declarations");

var stringBaseline = Path.Combine(managed, "string-baseline");
var stringSelected = Path.Combine(managed, "string-selected");
var stringDescriptor = Path.Combine(managed, "string-effects.json");
using (var module = ModuleDefinition.ReadModule(new MemoryStream(File.ReadAllBytes(library))))
    File.WriteAllText(stringDescriptor, JsonSerializer.Serialize(new {
        schema = 1, opaqueTypes = Array.Empty<string>(),
        calls = new[] { new { assembly = module.Assembly.Name.FullName,
            signature = "System.String ManagedLibrary::Echo(System.String)" } }
    }));
Run(["dotnet", ExtractorPath, "extract", managedAssembly, "ManagedEntry::Echo(string)", stringBaseline,
    "--reference", library]);
Run(["dotnet", ExtractorPath, "extract", managedAssembly, "ManagedEntry::Echo(string)", stringSelected,
    "--reference", library, "--external-effects", stringDescriptor]);
Run(["dotnet", ExtractorPath, "check", stringSelected]);
if (File.ReadAllText(Path.Combine(stringBaseline, "Extracted.lean")) !=
    File.ReadAllText(Path.Combine(stringSelected, "Extracted.lean")))
    throw new InvalidOperationException("An ignored effect selection changed the managed string extraction.");
Console.WriteLine("PASS ignored effects preserve managed signatures outside the effect operand profile");
