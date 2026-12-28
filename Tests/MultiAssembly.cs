#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include GeneratedEvidence.cs
#:include MultiAssemblyFixture.cs
#:include MultiAssemblyGenerics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../Extractor/ByteLiterals.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include StrictBindingFacts.cs
#:include StrictBindingDecoding.cs
#:include StrictBindingScaling.cs
#:include DeepBinding.cs
#:include ContractSidecars.cs

using System.Text.Json;
using System.Text.Json.Nodes;

// Two SDK-built assemblies: App calls into Lib, and Lib is passed as a pinned `--reference`.
MultiAssemblyFixture fixture = new("MultiAssembly");
Run(["dotnet", "run", "--file", "Tests/MetadataAssemblyIndexes.cs"]);
Run(["dotnet", "run", "--file", "Tests/ExactMetadataBytes.cs"]);
Run(["dotnet", "run", "--file", "Tests/StrictBindingFixture.cs"]);
string root = fixture.Root;
string[] cli = fixture.Cli;
const string libName = "MultiFixture.Lib";
const string unsigned = ", Culture=neutral, PublicKeyToken=null";
Run(["dotnet", "run", "--file", At("Tests/DeepCheckInputs.cs")]);
Run(["dotnet", "run", "--file", At("Tests/DeepSession.cs")]);
Run(["dotnet", "run", "--file", At("Tests/DeepDiagnostics.cs")]);
Run(["dotnet", "run", "--file", At("Tests/ConsumerDeepChecks.cs")]);
const string libraryText = """
namespace MultiFixture;
public struct Cell { public ulong Value; }
public static class Mix
{
    public static ulong Step(ulong x) => x * STEP;
    public static ulong Twice(ulong x) => Step(Step(x));
    public static void Bump(ref Cell cell) => cell.Value = Step(cell.Value);
}
public static class Seeded
{
    static Seeded() { System.GC.KeepAlive(new object()); }
    public static ulong Get(ulong x) => x;
}
public interface IFlag { static abstract bool IsActive { get; } }
public struct On : IFlag { public static bool IsActive => true; }
public struct Off : IFlag { public static bool IsActive => false; }
public interface IScale { static virtual ulong Scale(ulong x) => x * 2; }
public struct Plain : IScale { }
public interface IScaleTwice : IScale { static ulong IScale.Scale(ulong x) => x * 4; }
public struct Shadowed : IScaleTwice { }
public interface IGet { ulong Get(); }
public struct Holder : IGet { public ulong Value; public ulong Get() => Value + 1; }
public struct GenericOn<T> : IFlag where T : unmanaged { public static bool IsActive => true; }
public struct GenericPlain<T> : IScale where T : unmanaged { }
// Append new types after the methods whose tokens the strict audit cases name.
public sealed class Marker { }
public static class Limits
{
    public static readonly ulong Cap = 16777216;
    public static readonly ulong Seed = Echo(42);
    public static readonly int[] Table = new int[2];
    static ulong Echo(ulong x) => x;
    public static ulong Clamp(ulong x) => x < Cap ? x : Cap;
}
public struct StructLimits { public ulong Value; public static readonly ulong Seed = 42; }
""";

string Library(string name, string step, string properties = "") =>
    fixture.Build(name, libName, libraryText.Replace("STEP", step), properties);

string lib = Library("Lib", "3 + 1");
// Same identity with a different body, and the same body under a different version.
string substitute = Library("Substitute", "3 + 2");
string versioned = Library("Versioned", "3 + 1", "<AssemblyVersion>2.0.0.0</AssemblyVersion>");
// An assembly App references but extraction never pins.
string other = fixture.Build("Other", "MultiFixture.Other",
    "namespace MultiFixture.Other;\npublic interface IMarker { }\n");
string appDirectory = fixture.Project("App", "MultiFixture.App", "",
    """<ProjectReference Include="../Lib/Lib.csproj" /><ProjectReference Include="../Other/Other.csproj" />""");
File.WriteAllText(Path.Combine(appDirectory, "Application.cs"), """
using System.Runtime.CompilerServices;
namespace MultiFixture;
public static class Application
{
    public static ulong Direct(ulong x) => Mix.Step(x) + 1;
    public static ulong Take(Marker marker, ulong x) => x;
    public static ulong Nested(ulong x) => Mix.Twice(x);
    public static ulong Local(ulong x) { Cell cell = default; cell.Value = x; Mix.Bump(ref cell); return cell.Value; }
    public static ulong Size<T>(ulong x) where T : struct => x + (ulong)Unsafe.SizeOf<T>();
    public static ulong Seeded(ulong x) => MultiFixture.Seeded.Get(x);
    public static ulong Run<TFlag>(ulong x) where TFlag : struct, IFlag => TFlag.IsActive ? Mix.Step(x) : x;
    public static ulong Scaled<T>(ulong x) where T : struct, IScale => T.Scale(x);
    public static ulong Got(ulong x) { Holder holder = default; holder.Value = x; return Use(ref holder); }
    static ulong Use<T>(ref T value) where T : struct, IGet => value.Get();
    public static ulong Mine(ulong x) => Scaled<AppScale>(x);
    public static ulong RunGenericOn(ulong x) => Run<GenericOn<uint>>(x);
    public static ulong RunAppGenericOff(ulong x) => Run<AppGenericOff<uint>>(x);
    public static ulong ScaledGenericPlain(ulong x) => Scaled<GenericPlain<uint>>(x);
    public static string Text() => "carried user string";
}
// App structs and interfaces built on Lib's interfaces: dispatch reads both pinned assemblies.
public struct AppScale : IScale { public static ulong Scale(ulong x) => x + 9; }
public struct AppOn : IFlag { public static bool IsActive => true; }
public struct AppOff : IFlag { public static bool IsActive => false; }
public struct AppPlain : IScale { }
public interface IAppScale : IScale { static ulong IScale.Scale(ulong x) => x * 4; }
public struct AppDerived : IAppScale { }
public struct Marked : IScale, MultiFixture.Other.IMarker { }
public struct AppGenericOff<T> : IFlag where T : unmanaged { public static bool IsActive => false; }
public static class CounterCaller { public static ulong Read(ulong x) => Counter.Next(x); }
public struct Counter
{
    public ulong Value;
    public static ulong Next(ulong x)
    {
        Counter cell = default;
        cell.Value = x;
        return Mix.Step(cell.Value);
    }
}
public static class LimitReader
{
    public static ulong Capped(ulong x) => x < Limits.Cap ? x : Limits.Cap;
    public static ulong Seed() => Limits.Seed;
    public static ulong Clamped(ulong x) => Limits.Clamp(x);
    public static int Element() => Limits.Table[0];
    public static ulong StructSeed()
    {
        StructLimits value = default;
        value.Value = StructLimits.Seed;
        return value.Value;
    }
}
public sealed class ReaderException : System.Exception
{
    public readonly ulong Code;
    public ReaderException(ulong code) : base((string)null!) { Code = Mix.Step(code); }
    public static void Raise(ulong code) => throw new ReaderException(code);
}
""");
Run(["dotnet", "build", Path.Combine(appDirectory, "App.csproj"), "-c", "Release"]);
string app = Path.Combine(appDirectory, "bin", "MultiFixture.App.dll");
string libSha = Sha(lib);
if (Sha(substitute) == libSha)
    throw new InvalidOperationException("Precondition: the substitute must differ from the pinned reference.");

string Artifact(string name) => fixture.Artifact(name);
string[] Reference(string path) => MultiAssemblyFixture.Reference(path);
// Batch the ordinary proofs. Verify the bound CoreLib constructor in its own module.
GeneratedEvidence evidence = new(Path.Combine(root, "accepted"));

string Extract(string name, string selector, bool referencedBody, string[] extra)
{
    string artifact = Artifact(name);
    Run([.. cli, "extract", app, selector, artifact, .. Reference(lib), .. extra]);
    JsonElement identity =
        JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(artifact, "identity.json")));
    JsonElement pin = identity.GetProperty("references").EnumerateArray().Single();
    if (pin.GetProperty("sha256").GetString() != libSha ||
        !pin.GetProperty("assemblyIdentity").GetString()!.StartsWith(libName + ",", StringComparison.Ordinal))
        throw new InvalidOperationException("Artifact did not record the pinned reference: " + pin);
    string extracted = File.ReadAllText(Path.Combine(artifact, "Extracted.lean"));
    if (!extracted.Contains("def assembly1 : Extraction.AssemblyPin", StringComparison.Ordinal) ||
        extracted.Contains("assembly := assembly1, signature", StringComparison.Ordinal) != referencedBody)
        throw new InvalidOperationException("Certificate misattributes the referenced assembly's bodies: " + name);
    // The certificate depends on the program alone; byte hashes and MVIDs stay in identity.json.
    string[] rebuildSensitive = [libSha, Sha(app), pin.GetProperty("mvid").GetString()!,
        identity.GetProperty("mvid").GetString()!];
    if (rebuildSensitive.Any(value => extracted.Contains(value, StringComparison.OrdinalIgnoreCase)))
        throw new InvalidOperationException("Extracted.lean depends on assembly bytes: " + name);
    return extracted;
}

// The certificate and its proof module, without its import, join the batch.
void Proved(string name, string selector, string proof, bool referencedBody, params string[] extra)
{
    string path = Path.Combine(root, "accepted-" + name + ".lean");
    File.WriteAllText(path, Extract(name, selector, referencedBody, extra) + "\n" +
        File.ReadAllText(At(proof)).Replace("import Extracted", "", StringComparison.Ordinal));
    evidence.Add(path, "PASS cross-assembly " + name + ": pinned reference, attributed body and proof");
}

// The CLI path: `check` rehashes the pinned reference and regenerates the certificate first.
void Verified(string name, string selector, string proof, bool referencedBody, params string[] extra)
{
    _ = Extract(name, selector, referencedBody, extra);
    Run([.. cli, "verify", Artifact(name), "--proof", At(proof), "--theorem", "MultiAssemblyProof.correctness"],
        streamOutput: true, progress: "Verify " + name);
    Console.WriteLine("PASS cross-assembly " + name + ": verified through the CLI");
}

// Each constant flag decides whether Lib's `Mix.Step` is extracted at all.
void Decided(params (string Name, bool Stepped)[] runs)
{
    foreach ((string name, bool stepped) in runs)
        if (File.ReadAllText(Path.Combine(Artifact(name), "Extracted.lean"))
                .Contains("::MultiFixture.Mix\"", StringComparison.Ordinal) != stepped)
            throw new InvalidOperationException("Constant flag did not decide which branch is extracted: " + name);
}

Verified("Direct", "MultiFixture.Application::Direct(ulong)", "Tests/MultiAssembly/Direct.lean", referencedBody: true);
Proved("Counter", "MultiFixture.CounterCaller::Read(ulong)", "Tests/MultiAssembly/Counter.lean", referencedBody: true);
// A refutation of a callee from the reference names that callee with its own assembly and digest.
_ = Extract("StepRefuted", "MultiFixture.Application::Direct(ulong)", referencedBody: true, []);
string stepRefutation = Path.Combine(root, "StepRefuted.lean");
File.WriteAllText(stepRefutation, """
    import Extracted
    import CIL.Safety.MethodContract

    /-! A counterexample about Lib's `Mix.Step`, a callee of App's `Direct`. -/

    open CIL.Safety
    namespace MultiAssemblyProof

    /-- Promises that `Step` never returns. -/
    def neverReturns : MethodContract CIL.W64 CIL.W64 where
      args x := [.scalar (.i64 x)]
      results v := [.scalar (.i64 v)]
      pre _ _ := True
      footprint _ := []
      post _ _ _ _ := False

    /-- `Step 0` returns. -/
    theorem refuted : neverReturns.Refuted Extracted.program 1 :=
      .of_return (input := 0) (initial := Memory.empty) trivial
        (rfl : invoke Extracted.program 16 1 (neverReturns.args 0) Memory.empty = .ok _)
        (fun holds => holds.2.elim fun _ returned => returned.2)

    #print axioms refuted
    end MultiAssemblyProof
    """);
var refutedStep = Execute([.. cli, "verify", Artifact("StepRefuted"), "--proof", stepRefutation, "--theorem",
    "MultiAssemblyProof.refuted"]);
var refutedMethod = JsonDocument.Parse(File.ReadAllText(Path.Combine(Artifact("StepRefuted"), "failed.json")))
    .RootElement.GetProperty("method");
if (refutedMethod.GetProperty("entry").GetString() != "System.UInt64 MultiFixture.Mix::Step(System.UInt64)" ||
    refutedMethod.GetProperty("assembly").GetString()?.StartsWith(libName + ", ", StringComparison.Ordinal) != true ||
    refutedMethod.GetProperty("assemblySha256").GetString() != libSha)
    throw new InvalidOperationException($"A refuted callee was reported with another assembly:\n{refutedStep.Output}");
Console.WriteLine("PASS a refuted callee from a reference is reported with that assembly's identity and digest");
Proved("Nested", "MultiFixture.Application::Nested(ulong)", "Tests/MultiAssembly/Nested.lean", referencedBody: true);
Proved("Local", "MultiFixture.Application::Local(ulong)", "Tests/MultiAssembly/Local.lean", referencedBody: true);
// A reference built for net10.0 names the framework at 10.0.0.0, which the runtime binds to the platform's: its
// struct is laid out and its body runs as under net11.0.
string olderLib = Library("OlderLib", "3 + 1", "<TargetFramework>net10.0</TargetFramework>");
string olderAppDirectory = fixture.Project("OlderApp", "MultiFixture.OlderApp", "",
    """<ProjectReference Include="../OlderLib/OlderLib.csproj" />""");
File.WriteAllText(Path.Combine(olderAppDirectory, "OlderApplication.cs"), """
namespace MultiFixture;
public static class OlderApplication
{
    public static ulong Local(ulong x) { Cell cell = default; cell.Value = x; Mix.Bump(ref cell); return cell.Value; }
}
""");
Run(["dotnet", "build", Path.Combine(olderAppDirectory, "OlderApp.csproj"), "-c", "Release"]);
string olderArtifact = Artifact("OlderFramework");
Run([.. cli, "extract", Path.Combine(olderAppDirectory, "bin", "MultiFixture.OlderApp.dll"),
    "MultiFixture.OlderApplication::Local(ulong)", olderArtifact, .. Reference(olderLib)]);
string olderPath = Path.Combine(root, "accepted-OlderFramework.lean");
File.WriteAllText(olderPath, File.ReadAllText(Path.Combine(olderArtifact, "Extracted.lean")) + "\n" +
    File.ReadAllText(At("Tests/MultiAssembly/Local.lean")).Replace("import Extracted", "", StringComparison.Ordinal));
evidence.Add(olderPath, "PASS cross-assembly OlderFramework: a net10.0 reference's struct and body under net11.0");
// Only the layout comes from Lib here, so no body is attributed to it.
Proved("Size", "MultiFixture.Application::Size(ulong)", "Tests/MultiAssembly/Size.lean", referencedBody: false,
    "--type-argument", "MultiFixture.Cell, " + libName);

// Constrained static dispatch to flag structs declared in Lib; each constant getter folds its branch away.
const string run = "MultiFixture.Application::Run(ulong)";
Proved("RunOff", run, "Tests/MultiAssembly/RunOff.lean", referencedBody: true,
    "--type-argument", "MultiFixture.Off, " + libName);
Proved("RunOn", run, "Tests/MultiAssembly/RunOn.lean", referencedBody: true,
    "--type-argument", "MultiFixture.On, " + libName);
Decided(("RunOff", false), ("RunOn", true));
// A Lib interface's static virtual default body, and an instance slot reached through a Lib struct.
Proved("Scaled", "MultiFixture.Application::Scaled(ulong)", "Tests/MultiAssembly/Scaled.lean",
    referencedBody: true, "--type-argument", "MultiFixture.Plain, " + libName);
Proved("Got", "MultiFixture.Application::Got(ulong)", "Tests/MultiAssembly/Got.lean", referencedBody: true);
// Lib's derived interface re-implements its own default, which the runtime prefers.
const string scaled = "MultiFixture.Application::Scaled(ulong)";
Proved("Shadowed", scaled, "Tests/MultiAssembly/Quadrupled.lean", referencedBody: true,
    "--type-argument", "MultiFixture.Shadowed, " + libName);

// App structs implementing Lib interfaces: App's own getter and Scale, Lib's default body and App's derived
// interface body. Each constant App getter decides which branch is extracted, as a Lib one does.
Proved("RunAppOn", run, "Tests/MultiAssembly/RunOn.lean", referencedBody: true,
    "--type-argument", "MultiFixture.AppOn");
Proved("RunAppOff", run, "Tests/MultiAssembly/RunOff.lean", referencedBody: false,
    "--type-argument", "MultiFixture.AppOff");
Decided(("RunAppOff", false), ("RunAppOn", true));
Proved("Mine", "MultiFixture.Application::Mine(ulong)", "Tests/MultiAssembly/Mine.lean", referencedBody: false);
Proved("ScaledAppPlain", scaled, "Tests/MultiAssembly/Scaled.lean", referencedBody: true,
    "--type-argument", "MultiFixture.AppPlain");
Proved("ScaledAppDerived", scaled, "Tests/MultiAssembly/Quadrupled.lean", referencedBody: false,
    "--type-argument", "MultiFixture.AppDerived");

// Closed generic struct receivers of either assembly: a Lib flag and an App flag, each closed at its type
// argument, fold their branch, and a Lib generic struct runs Lib's default body.
Proved("RunGenericOn", "MultiFixture.Application::RunGenericOn(ulong)", "Tests/MultiAssembly/RunOn.lean",
    referencedBody: true);
Proved("RunAppGenericOff", "MultiFixture.Application::RunAppGenericOff(ulong)",
    "Tests/MultiAssembly/RunOff.lean", referencedBody: false);
Decided(("RunAppGenericOff", false), ("RunGenericOn", true));
Proved("ScaledGenericPlain", "MultiFixture.Application::ScaledGenericPlain(ulong)",
    "Tests/MultiAssembly/Scaled.lean", referencedBody: true);

// The constructor carries Lib's rows before the System.Runtime facade and CoreLib.
Verified("ReaderException", "MultiFixture.ReaderException::Raise(ulong)",
    "Tests/MultiAssembly/ReaderException.lean", referencedBody: true);

// Static readonly values and static constructors of Lib types, under initialization assumptions named
// `Namespace.Type, Assembly`: App loads Lib's literal and helper-initialized fields, and Lib loads its own.
const string capped = "MultiFixture.LimitReader::Capped(ulong)";
const string limitsType = "MultiFixture.Limits";
string[] limits = ["--assume-initialized", limitsType + ", " + libName];
Proved("Capped", capped, "Tests/MultiAssembly/Capped.lean",
    referencedBody: false, limits);
Proved("Seed", "MultiFixture.LimitReader::Seed()", "Tests/MultiAssembly/Seed.lean",
    referencedBody: true, limits);
Proved("StructSeed", "MultiFixture.LimitReader::StructSeed()", "Tests/MultiAssembly/Seed.lean",
    referencedBody: false, "--assume-initialized", "MultiFixture.StructLimits, " + libName);
Proved("Clamped", "MultiFixture.LimitReader::Clamped(ulong)", "Tests/MultiAssembly/Capped.lean",
    referencedBody: true, limits);
Proved("Seeded", "MultiFixture.Application::Seeded(ulong)", "Tests/MultiAssembly/Seeded.lean",
    referencedBody: true, "--assume-initialized", "MultiFixture.Seeded, " + libName);
JsonElement limitsIdentity = JsonSerializer.Deserialize<JsonElement>(
    File.ReadAllText(Path.Combine(Artifact("Clamped"), "identity.json")));
string limitsAssembly = limitsIdentity.GetProperty("references")[0].GetProperty("assemblyIdentity").GetString()!;
JsonElement assumption = limitsIdentity.GetProperty("initializationAssumptions").EnumerateArray().Single();
JsonElement capField = limitsIdentity.GetProperty("staticIdentities").EnumerateArray().Single();
const string capName = "System.UInt64 MultiFixture.Limits::Cap";
if (assumption.GetProperty("assemblyIdentity").GetString() != limitsAssembly ||
    assumption.GetProperty("typeName").GetString() != limitsType ||
    capField.GetProperty("assemblyIdentity").GetString() != limitsAssembly ||
    capField.GetProperty("fieldName").GetString() != capName ||
    limitsIdentity.GetProperty("staticValues").EnumerateArray().Single().GetString() != capName + ", " + libName)
    throw new InvalidOperationException("A referenced initialization assumption is not scoped to its assembly:\n" +
        limitsIdentity);
Run([.. cli, "check", Artifact("Clamped")]);
Console.WriteLine("PASS a referenced type's initialization assumption and static value name its pinned assembly");

// Compile the caller against the original facade, then supply the facade that forwards the type.
(string Caller, string[] References) ProveForwardedCall()
{
    const string facadeName = "ForwardFacade";
    const string classes = " public class Shape { } public sealed class Second : Shape { } " +
        "public static class Family { public sealed class Child : Shape { } }";
    fixture.Build("OriginalFacade", facadeName,
        "namespace Forward; public static class Value { public static int Next(int input) => input; }" + classes);
    var caller = fixture.Build("ForwardCaller", "ForwardCaller",
        "namespace Forward; public static class Entry { public static int Run(int value) => Value.Next(value); " +
        "public static int Test(Shape value) => value is Second ? 1 : value is Family.Child ? 2 : 0; }",
        references: """<ProjectReference Include="../OriginalFacade/OriginalFacade.csproj" />""");
    var implementation = fixture.Build("ForwardImplementation", "ForwardImplementation",
        "namespace Forward; public static class Value { public static int Next(int input) => input + 1; }" + classes);
    var facade = fixture.Build("ForwardFacade", facadeName,
        """
        [assembly: System.Runtime.CompilerServices.TypeForwardedTo(typeof(Forward.Value))]
        [assembly: System.Runtime.CompilerServices.TypeForwardedTo(typeof(Forward.Shape))]
        [assembly: System.Runtime.CompilerServices.TypeForwardedTo(typeof(Forward.Second))]
        [assembly: System.Runtime.CompilerServices.TypeForwardedTo(typeof(Forward.Family))]
        """,
        references: """<ProjectReference Include="../ForwardImplementation/ForwardImplementation.csproj" />""");
    var artifact = Artifact("ForwardedCall");
    Run([.. cli, "extract", caller, "Entry::Run(int)", artifact, .. Reference(facade), .. Reference(implementation)]);
    var proof = Path.Combine(root, "accepted-ForwardedCall.lean");
    File.WriteAllText(proof, File.ReadAllText(Path.Combine(artifact, "Extracted.lean")) + """

        open CIL in
        theorem forwarded_call (value : W32) :
            (Safety.invoke Extracted.program 16 0 [.scalar (.i32 value)] Safety.Memory.empty).map Prod.snd =
              .ok [.scalar (.i32 (value + 1))] := rfl
        #print axioms forwarded_call
        """);
    evidence.Add(proof, "PASS a facade binds the implementation used by a compiled caller");
    var classTest = Artifact("ForwardedClass");
    Run([.. cli, "extract", caller, "Forward.Entry::Test(Forward.Shape)", classTest,
        .. Reference(facade), .. Reference(implementation)]);
    var pins = Path.Combine(classTest, "inputs.sha256");
    File.WriteAllLines(pins, new[] { caller, facade, implementation }.Select(path => Sha(path) + "  " + path));
    Run([.. cli, "verify", classTest, "--proof", At("Tests/MultiAssembly/ForwardedClass.lean"),
        "--theorem", "ForwardedClass.correctness", "--deep-checks", pins]);
    using var report = JsonDocument.Parse(File.ReadAllText(Path.Combine(classTest, "verified.json")));
    var fact = report.RootElement.GetProperty("binding").GetProperty("facts").EnumerateArray()
        .Single(item => item.GetProperty("id").GetString() == "dispatch-catalogs");
    if (fact.GetProperty("status").GetString() != "reconfirmed" ||
        fact.GetProperty("theorem").GetString() != "BindingAudit.dispatchCatalogs")
        throw new InvalidDataException("Expected the forwarded class test to bind the defining TypeDef: " + fact);
    var renamedFacade = Path.Combine(fixture.Root, "RenamedNestedExport.dll");
    using (var image = Mono.Cecil.ModuleDefinition.ReadModule(facade))
    {
        image.ExportedTypes.Single(row => row.FullName == "Forward.Family/Child").Name = "Renamed";
        image.Write(renamedFacade);
    }
    fixture.RejectedExtract("renamed nested class export", "Missing type forwarder: Forward.Family/Child",
        caller, "Forward.Entry::Test(Forward.Shape)", [.. Reference(renamedFacade), .. Reference(implementation)]);
    Console.WriteLine("PASS forwarded class tests distinguish null, base, top-level and nested derived objects");
    return (caller, [facade, implementation]);
}

var forwarded = ProveForwardedCall();

evidence.Check();

void Rejected(string name, string marker, string[] command) => MultiAssemblyFixture.Rejected(name, marker, command);

string RejectedExtract(string name, string marker, string selector, params string[] extra) =>
    fixture.RejectedExtract(name, marker, app, selector, extra);

const string direct = "MultiFixture.Application::Direct(ulong)";
// Cecil's ambient resolver would find Lib beside App; without a pin the call stays external.
RejectedExtract("missing reference", "External managed dependency", direct);
RejectedExtract("duplicate reference", "Duplicate pinned assembly identity", direct,
    [.. Reference(lib), .. Reference(lib)]);
RejectedExtract("version mismatch", "Pinned assembly does not match its reference", direct, Reference(versioned));
RejectedExtract("platform reference", "Platform assemblies are runtime models",
    direct, [.. Reference(lib), .. Reference(typeof(object).Assembly.Location)]);
RejectedExtract("referenced static initialiser",
    $"pass --assume-initialized \"MultiFixture.Seeded, {libName}\"",
    "MultiFixture.Application::Seeded(ulong)", Reference(lib));
RejectedExtract("referenced static value", $"requires --assume-initialized \"{limitsType}, {libName}\"",
    capped, Reference(lib));
RejectedExtract("referenced static array", "Unsupported referenced static array",
    "MultiFixture.LimitReader::Element()", [.. Reference(lib), .. limits]);
// A referenced type is named with its assembly; the bare name could be any pinned assembly's type.
RejectedExtract("unqualified referenced initialization", "Initialization assumption must name a type",
    capped, [.. Reference(lib), "--assume-initialized", limitsType]);
string[] bothVersions = [.. Reference(lib), .. Reference(versioned)];
RejectedExtract("ambiguous initialization", "Ambiguous initialization assumption",
    capped, [.. bothVersions, .. limits]);
// Resolve the assembly before checking whether its type has a static constructor.
string noInitializer = Path.Combine(root, "NoInitializer.dll");
using (var image = Mono.Cecil.ModuleDefinition.ReadModule(versioned))
{
    var methods = image.GetType(limitsType).Methods;
    methods.Remove(methods.Single(method => method.IsConstructor && method.IsStatic));
    image.Write(noInitializer);
}
RejectedExtract("shared name with one initializer", "Ambiguous initialization assumption",
    capped, [.. Reference(lib), .. Reference(noInitializer), .. limits]);
string qualifiedLimits = limitsType + ", " + limitsAssembly;
RejectedExtract("duplicate initialization aliases", "Duplicate initialization assumption",
    capped, [.. Reference(lib), .. limits, "--assume-initialized", qualifiedLimits]);
RejectedExtract("wrong version initialized", $"requires --assume-initialized \"{qualifiedLimits}\"",
    capped, [.. bothVersions, "--assume-initialized", limitsType + ", " +
        System.Reflection.AssemblyName.GetAssemblyName(versioned).FullName]);
Run([.. cli, "extract", app, capped, Artifact("Qualified"), .. bothVersions,
    "--assume-initialized", qualifiedLimits]);
Run([.. cli, "check", Artifact("Qualified")]);
RejectedExtract("unpinned entry type argument", "no single pinned --reference assembly",
    "MultiFixture.Application::Size(ulong)", "--type-argument", "MultiFixture.Cell, Other");
// An interface of an unpinned assembly could hide a more specific body, so the default is not selected.
RejectedExtract("unpinned receiver interface", "Unpinned assembly reference: MultiFixture.Other",
    scaled, [.. Reference(lib), "--type-argument", "MultiFixture.Marked"]);

// A pinned type its assembly does not define is refused (by the class check, ahead of the metadata slice's own
// "Unresolved pinned type" backstop), unlike a custom modifier, which needs no definition at all.
string gone = fixture.Build("Gone", libName, libraryText.Replace("STEP", "3 + 1")
    .Replace("public sealed class Marker { }", ""));
RejectedExtract("pinned type without definition", "Unresolved class: MultiFixture.Marker",
    "MultiFixture.Application::Take(MultiFixture.Marker,ulong)", Reference(gone));
// No extraction reaches the metadata slice's own refusal, since the aggregate and class checks run first, so the
// collector is called directly on the method whose signature names the pinned type the library no longer defines.
{
    const System.Reflection.BindingFlags Internal = System.Reflection.BindingFlags.Instance |
        System.Reflection.BindingFlags.NonPublic | System.Reflection.BindingFlags.Public;
    var extractor = System.Reflection.Assembly.LoadFrom(ExtractorPath);
    var pinnedType = extractor.GetType("Nethermind.LeanCIL.PinnedAssemblies", throwOnError: true)!;
    var sourceType = pinnedType.GetNestedType("Source", System.Reflection.BindingFlags.NonPublic |
        System.Reflection.BindingFlags.Public)!;
    var sources = (System.Collections.IList)Activator.CreateInstance(typeof(List<>).MakeGenericType(sourceType))!;
    sources.Add(Activator.CreateInstance(sourceType, gone, null)!);
    var pinned = Activator.CreateInstance(pinnedType, Internal, null,
        [File.ReadAllBytes(app), Sha(app), sources, null], null)!;
    var slices = Activator.CreateInstance(extractor.GetType("Nethermind.LeanCIL.MetadataSlices", throwOnError: true)!,
        pinned)!;
    var selected = (Mono.Cecil.ModuleDefinition)pinnedType.GetProperty("Selected", Internal)!.GetValue(pinned)!;
    var original = (Mono.Cecil.ModuleDefinition)pinnedType.GetMethod("Original", Internal)!
        .Invoke(pinned, [selected])!;
    var take = original.GetType("MultiFixture.Application").Methods.Single(method => method.Name == "Take");
    var collect = slices.GetType().GetMethod("Method", Internal)!;
    try
    {
        collect.Invoke(slices, [take, Array.Empty<uint>(), false, Array.Empty<Mono.Cecil.TypeDefinition>()]);
        throw new InvalidOperationException("The metadata slice accepted a pinned type with no definition.");
    }
    catch (System.Reflection.TargetInvocationException refusal) when (
        refusal.InnerException is InvalidDataException { Message: "Unresolved pinned type: MultiFixture.Marker" })
    {
        Console.WriteLine("PASS the metadata slice refuses a pinned non-modifier type with no definition");
    }
}

// Extraction is deterministic across processes. The order of --reference options numbers the pins in the
// certificate, so only extractions with the same order write the same files; every order pins the same assemblies.
void Deterministic(string name, string selector, string[][] referenceOrders, params string[] extra)
{
    string[] outputs = [.. referenceOrders.Select((references, index) =>
    {
        string output = Artifact("determinism-" + name + "-" + index);
        Run([.. cli, "extract", app, selector, output, .. references.SelectMany(Reference), .. extra]);
        return output;
    })];
    string[] Pins(string output) => [.. JsonSerializer.Deserialize<JsonElement>(
            File.ReadAllText(Path.Combine(output, "identity.json"))).GetProperty("references").EnumerateArray()
        .Select(pin => pin.GetProperty("sha256").GetString()!).Order(StringComparer.Ordinal)];
    for (int index = 1; index < outputs.Length; index++)
    {
        int same = Array.FindIndex(referenceOrders, order => order.SequenceEqual(referenceOrders[index]));
        if (same < index && FirstDifference(outputs[same], outputs[index]) is { } difference)
            throw new InvalidOperationException($"Extraction of {name} is not deterministic: {difference}");
        if (!Pins(outputs[0]).SequenceEqual(Pins(outputs[index])))
            throw new InvalidOperationException($"Reference order changed the pinned assemblies of {name}");
    }
    Console.WriteLine($"PASS cross-assembly {name}: {outputs.Length} extractions write identical files per order");
}

string[][] twice = [[lib], [lib]];
string[][] bothOrders = [[lib, other], [lib, other], [other, lib], [other, lib]];
Deterministic("Direct", direct, twice);
Deterministic("Size", "MultiFixture.Application::Size(ulong)", twice,
    "--type-argument", "MultiFixture.Cell, " + libName);
Deterministic("RunGenericOn", "MultiFixture.Application::RunGenericOn(ulong)", twice);
Deterministic("PlainBothPins", scaled, bothOrders, "--type-argument", "MultiFixture.Plain, " + libName);
Deterministic("MarkedBothPins", scaled, bothOrders, "--type-argument", "MultiFixture.Marked");

// Proofs bind bodies by unscoped signature, so a same-named type in two pinned assemblies is rejected.
string aliasDirectory = fixture.Project("Alias", "MultiFixture.Alias", "",
    """<ProjectReference Include="../Lib/Lib.csproj" Aliases="lib" />""");
File.WriteAllText(Path.Combine(aliasDirectory, "Twin.cs"), """
extern alias lib;
namespace MultiFixture;
public static class Mix { public static ulong Step(ulong x) => x + 7; }
public static class Twin { public static ulong Both(ulong x) => lib::MultiFixture.Mix.Step(x) + Mix.Step(x); }
""");
Run(["dotnet", "build", Path.Combine(aliasDirectory, "Alias.csproj"), "-c", "Release"]);
Rejected("ambiguous signature", "Ambiguous method signature across pinned assemblies",
    [.. cli, "extract", Path.Combine(aliasDirectory, "bin", "MultiFixture.Alias.dll"),
        "MultiFixture.Twin::Both(ulong)", Path.Combine(root, "r-ambiguous"), .. Reference(lib)]);

// Each tampered copy starts from a verified artifact; `verify` must recheck every pinned reference.
string Copy(string name, string source = "Direct")
{
    string copy = Path.Combine(root, "t-" + name);
    Directory.CreateDirectory(copy);
    foreach (string file in Directory.EnumerateFiles(Artifact(source)))
        File.Copy(file, Path.Combine(copy, Path.GetFileName(file)));
    return copy;
}

string[] Verify(string artifact) => [.. cli, "verify", artifact, "--proof", At("Tests/MultiAssembly/Direct.lean"),
    "--theorem", "MultiAssemblyProof.correctness"];

void Edit(string path, Action<JsonObject> change)
{
    JsonObject document = JsonNode.Parse(File.ReadAllText(path))!.AsObject();
    change(document);
    File.WriteAllText(path, document.ToJsonString());
}

string pinnedPath = Path.Combine(root, "Pinned", libName + ".dll");
Directory.CreateDirectory(Path.GetDirectoryName(pinnedPath)!);
File.Copy(lib, pinnedPath);
string swapped = Path.Combine(root, "x-Swapped");
Run([.. cli, "extract", app, direct, swapped, .. Reference(pinnedPath)]);
Run([.. cli, "verify", swapped, "--proof", At("Tests/MultiAssembly/Direct.lean"),
    "--theorem", "MultiAssemblyProof.correctness"]);
File.Copy(substitute, pinnedPath, overwrite: true);
Rejected("substituted reference", "Referenced assembly hash mismatch", Verify(swapped));

string hashed = Copy("Hash");
Edit(Path.Combine(hashed, "identity.json"), identity =>
    identity["references"]![0]!["sha256"] = new string('0', 64));
Rejected("changed reference hash", "Referenced assembly hash mismatch", Verify(hashed));

string renamed = Copy("Identity");
Edit(Path.Combine(renamed, "identity.json"), identity =>
    identity["references"]![0]!["assemblyIdentity"] = libName + ", Version=9.0.0.0" + unsigned);
Rejected("changed reference identity", "is not the recorded " + libName + ", Version=9.0.0.0", Verify(renamed));

string dropped = Copy("Dropped");
Edit(Path.Combine(dropped, "identity.json"), identity => identity["references"] = new JsonArray());
Rejected("dropped reference", "External managed dependency", Verify(dropped));

// `check` regenerates the certificate and hashes the bytes; Lean rejects a misattributed body.
string extractedSource = File.ReadAllText(Path.Combine(Artifact("Direct"), "Extracted.lean"));
string libIdentity = libName + ", Version=0.1.0.0" + unsigned;
string appIdentity = "MultiFixture.App, Version=0.1.0.0" + unsigned;
const string libPinDefinition = "def assembly1 : Extraction.AssemblyPin := ⟨assembly1Identity⟩";
if (!extractedSource.Contains(libPinDefinition, StringComparison.Ordinal))
    throw new InvalidOperationException("Precondition: the certificate must pin the library as assembly1");
foreach ((string name, string from, string to) in new[]
{
    ("misattributed body", "assembly := assembly1, signature", "assembly := assembly0, signature"),
    ("duplicate certificate identity", libPinDefinition,
        libPinDefinition.Replace("⟨assembly1Identity⟩", "⟨assembly0Identity⟩", StringComparison.Ordinal))
})
{
    string forged = Copy(name.Replace(' ', '-'));
    string lean = Path.Combine(forged, "Extracted.lean");
    File.WriteAllText(lean, extractedSource.Replace(from, to, StringComparison.Ordinal));
    Rejected(name, "Stale", Verify(forged));
    (int Code, string Output, string Stdout, string Stderr) kernel =
        Execute(["lake", "env", "lean", lean], cwd: FixturePackage());
    if (kernel.Code == 0 || !kernel.Output.Contains("Extraction.AttributionValid", StringComparison.Ordinal))
        throw new InvalidOperationException($"Lean accepted the forged certificate {name}: {kernel.Output}");
    Console.WriteLine("PASS Lean rejected " + name);
}
// A dispatch catalog that moves the Lib interface into App no longer resolves the Lib receiver's slot.
string catalogued = Copy("Catalog", "RunOn");
string catalog = Path.Combine(catalogued, "Extracted.lean");
string[] catalogLines = File.ReadAllLines(catalog);
int dispatch = Array.FindIndex(catalogLines,
    line => line.StartsWith("def method0DispatchTypes", StringComparison.Ordinal));
if (dispatch < 0 || !catalogLines[dispatch].Contains(libIdentity, StringComparison.Ordinal))
    throw new InvalidOperationException("Precondition: Run<On> must catalog the Lib flag interface.");
catalogLines[dispatch] = catalogLines[dispatch].Replace(libIdentity, appIdentity, StringComparison.Ordinal);
File.WriteAllLines(catalog, catalogLines);
Rejected("moved dispatch catalog", "Stale", [.. cli, "verify", catalogued, "--proof",
    At("Tests/MultiAssembly/RunOn.lean"), "--theorem", "MultiAssemblyProof.correctness"]);
(int Code, string Output, string Stdout, string Stderr) moved =
    Execute(["lake", "env", "lean", catalog], cwd: FixturePackage());
if (moved.Code == 0 || !moved.Output.Contains("ConstrainedCallsValid", StringComparison.Ordinal))
    throw new InvalidOperationException("Lean accepted a dispatch catalog moved to another assembly: " + moved.Output);
Console.WriteLine("PASS Lean rejected moved dispatch catalog");
// The App receiver's catalog reads Lib's IScale entry; attributing that entry to App's pin fails dispatch.
string repinned = Copy("Repinned", "ScaledAppDerived");
string repinnedCatalog = Path.Combine(repinned, "Extracted.lean");
const string libPinText = "assembly := assembly1 }";
string repinnedSource = File.ReadAllText(repinnedCatalog);
if (!repinnedSource.Contains(libPinText, StringComparison.Ordinal))
    throw new InvalidOperationException("Precondition: Scaled<AppDerived> must catalog a Lib entry.");
File.WriteAllText(repinnedCatalog, repinnedSource.Replace(libPinText,
    "assembly := assembly0 }", StringComparison.Ordinal));
(int Code, string Output, string Stdout, string Stderr) repinnedKernel =
    Execute(["lake", "env", "lean", repinnedCatalog], cwd: FixturePackage());
if (repinnedKernel.Code == 0 || !repinnedKernel.Output.Contains("ConstrainedCallsValid", StringComparison.Ordinal))
    throw new InvalidOperationException("Lean accepted a catalog entry outside its pin: " + repinnedKernel.Output);
Console.WriteLine("PASS Lean rejected catalog entry attributed to another pin");
// A well-formed sidecar for Lib: the explicit import is rejected because Lib is also a pinned reference.
JsonObject contract = JsonNode.Parse(File.ReadAllText(At("Tests/ContractImports/Lib.leancil.contracts")))!.AsObject();
contract["frameworkKey"] = ContractFrameworkKey();
JsonElement libPin = JsonSerializer.Deserialize<JsonElement>(
    File.ReadAllText(Path.Combine(Artifact("Direct"), "identity.json"))).GetProperty("references")[0];
string placeholder = new('0', 64);
string export = libIdentity + "::System.UInt64 MultiFixture.Mix::Step(System.UInt64)";
contract["assemblyIdentity"] = libIdentity;
contract["mvid"] = libPin.GetProperty("mvid").GetString();
contract["implementationSha256"] = libSha;
contract["interfaceModules"]![0]!["name"] = "LibContract";
contract["interfaceModules"]![0]!["source"] = "-- not compiled: extraction rejects the import first";
contract["exports"]![0]!["identity"] = export;
contract["exports"]![0]!["closureDigest"] = placeholder;
contract["certifications"]![0]!["identity"] = export;
contract["certifications"]![0]!["closureDigest"] = placeholder;
contract["certifications"]![0]!["implementationSha256"] = libSha;
BindContractInterface(contract);
string interfaceDigest = contract["interfaceDigest"]!.GetValue<string>();
string libSidecar = Path.Combine(root, libName + ".leancil.contracts");
File.WriteAllText(libSidecar, contract.ToJsonString());
string[] import = ["--import", libSidecar, "--import-sha256", libName + "=" + libSha,
    "--import-interface-sha256", libName + "=" + interfaceDigest];
// Without the pin the same sidecar passes reading, so the rejection below is the conflict itself.
(int Code, string Output, string Stdout, string Stderr) imported =
    Execute([.. cli, "extract", app, direct, Path.Combine(root, "r-import-only"), .. import]);
if (imported.Output.Contains("framework key mismatch", StringComparison.Ordinal) ||
    imported.Output.Contains("Invalid contract", StringComparison.Ordinal) ||
    imported.Output.Contains("cannot be both", StringComparison.Ordinal))
    throw new InvalidOperationException("Precondition: the Lib sidecar must read as a contract: " + imported.Output);
RejectedExtract("import and reference", "An assembly cannot be both a typed import and an extracted reference",
    direct, [.. import, .. Reference(lib)]);
Console.WriteLine("PASS pinned referenced assemblies: proofs, missing, duplicate, substituted, misattributed");

// Generic structs and generic class statics run in the same job with their own Lib and App.
var generic = CheckGenericAssemblies();

// The strict binding library decodes images as an independent reader does, and its own tests pass.
Run(["lake", "build", "StrictBinding", "Tests.StrictBinding"], FixturePackage(),
    progress: "Building strict binding tests");
Console.WriteLine("PASS strict binding library: SHA-256, SHA-1, container and table decoding tests");
CheckBindingDecoding(Path.Combine(root, "binding"));
// The slices the extractor carries for every method of the fixture and of both assembly pairs.
string strictFixture = Path.Combine(root, "StrictFixture.dll");
File.WriteAllBytes(strictFixture, StrictBindingFacts.ReadImage(File.ReadAllText(Fixture)));
CheckExtractedSlices(Path.Combine(root, "binding-slices"), FixturePackage(),
    (strictFixture, []), (app, [lib]), (lib, []),
    (generic.App, [generic.Lib]), (generic.Lib, []), forwarded);
CheckBindingScaling(Path.Combine(root, "binding-scaling"));
CheckDeepBinding(root, cli, Artifact("Direct"), app, lib, libName, Verify(Artifact("Direct")));
