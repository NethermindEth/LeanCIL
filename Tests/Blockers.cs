#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include BlockerPdb.cs
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Text.Json;

Run(["dotnet", "run", "--file", At("Tests/SourceDiagnostics.cs"), "--", "--admission", ExtractorPath]);

const string holeCorpus = "Tests/HoleCorpus.cs";
string[] holeArguments = ["--admission-report", At("artifacts/SelfAdmission/blockers.json")];
var holeCommand = SelectFixture(holeCorpus, holeArguments);
if (holeCommand is null)
{
    // Build before admission. The project reference can replace the extractor whose hash the report records.
    Run(["dotnet", "build", holeCorpus, "-c", "Release",
        "-p:EnforceCodeStyleInBuild=true", "-p:GenerateDocumentationFile=true"], progress: "Building " + holeCorpus);
    holeCommand = FixtureCommand(holeCorpus, holeArguments, prepared: true);
}

// Admission report: shared blockers are deduplicated with every chain, excluded branches stay silent.
var directory = At("artifacts/Blockers");
var source = Path.Combine(directory, "Assembly");
Directory.CreateDirectory(source);
File.WriteAllText(Path.Combine(source, "Fixture.csproj"), """
<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net11.0</TargetFramework>
<Optimize>true</Optimize><AllowUnsafeBlocks>true</AllowUnsafeBlocks>
<EmbedUntrackedSources>false</EmbedUntrackedSources></PropertyGroup></Project>
""");
var fixture = """
using System.Runtime.CompilerServices;
using System.Runtime.Intrinsics.X86;

public static class Fixture
{
    public static ulong Admitted(ulong x, ulong y) => x + y;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Helper(int x) => System.GC.GetGeneration(new float[x]);

    public static int First(int x) => Helper(x);

    public static int Second(int x) => Helper(x) + 1;

    public static int External(int x) => x + System.Environment.ProcessorCount;

    public static int Size<T>() where T : unmanaged => Unsafe.SizeOf<T>();

    static T Identity<T>(T value) => value;

    public static ulong Excluded(ulong x, ulong y)
    {
        x = Identity(x);
        if (Avx2.IsSupported) return (ulong)System.GC.GetGeneration(new double[(int)x]);
        return x + y;
    }

    public static int Mapped(int x)
    {
    #line 301 "First.cs"
        x += 3;
    #line 501 "Second.cs"
        return x * 5;
    #line default
    }
}

public struct Pair
{
    public int First;
    public long Second;
}

public sealed class Counter
{
    int total;

    public int Add(int x)
    {
        total += x;
        return new decimal[x].Length;
    }
}

public static class Signatures
{
    public static int Measure(object text, int x) => new decimal[x].Length;
}

public struct Point
{
    public int X { get; init; }
}

public static class Views
{
    static int value;

    public static ref readonly int Peek(int x)
    {
        value = new decimal[x].Length;
        return ref value;
    }
}

public struct Cell<T>
{
    public int Twice(int x) => new decimal[x].Length + x;
}

public static class Seeded
{
    public static readonly int Seed = System.Environment.TickCount;
}

public sealed class Singleton
{
    public static readonly Singleton Instance = new();
    public Singleton() { }
    public static int Get(int x) => x;
}

public readonly ref struct DigitState
{
    public readonly System.ReadOnlySpan<byte> Digits;
    public readonly int Start;
    public readonly int Count;
    public readonly int Leading;

    public DigitState(System.ReadOnlySpan<byte> digits, int start, int count, int leading)
    {
        Digits = digits;
        Start = start;
        Count = count;
        Leading = leading;
    }

    public byte Last() => Digits[Start + Count - 1];
}

public readonly ref struct State<T> where T : unmanaged
{
    public readonly System.ReadOnlySpan<T> Digits;

    public State(System.ReadOnlySpan<T> digits) => Digits = digits;

    public T First() => Digits[0];
}

public ref struct SpanHolder
{
    public System.ReadOnlySpan<int> Digits;
}

public enum Shade : byte { Light, Dark }

public ref struct ShadeHolder
{
    public System.Span<Shade> Shades;
}

public ref struct PointHolder
{
    public System.Span<Point> Points;
}

public struct Raw16
{
    public long Low;
    public long High;
}

public static class SpanFields
{
    public static System.ReadOnlySpan<int> CopyField(ref SpanHolder holder)
    {
        ref System.ReadOnlySpan<int> digits = ref holder.Digits;
        return digits;
    }

    public static byte ReadAfterWrite(byte[] digits, byte replacement)
    {
        var state = new DigitState(digits, 1, digits.Length - 1, 0);
        digits[digits.Length - 1] = replacement;
        return state.Last();
    }

    public static byte FirstByte(byte[] digits) => new State<byte>(digits).First();

    public static int FirstInt(int[] digits) => new State<int>(digits).First();

    public static bool HolderReferences() => RuntimeHelpers.IsReferenceOrContainsReferences<SpanHolder>();

    public static int ShadeCount(ref ShadeHolder holder) => holder.Shades.Length;

    public static int PointCount(ref PointHolder holder) => holder.Points.Length;

    public static Raw16 Forge(byte[] bytes) =>
        Unsafe.BitCast<SpanHolder, Raw16>(Unsafe.ReadUnaligned<SpanHolder>(ref bytes[0]));

    public static void Disguise(byte[] bytes, Raw16 raw) =>
        Unsafe.WriteUnaligned(ref bytes[0], Unsafe.BitCast<Raw16, SpanHolder>(raw));

    public static unsafe Raw16 ReadAt(nint address) =>
        Unsafe.BitCast<SpanHolder, Raw16>(Unsafe.Read<SpanHolder>((void*)address));
}
""";
File.WriteAllText(Path.Combine(source, "Fixture.cs"), fixture);
Run(["dotnet", "build", Path.Combine(source, "Fixture.csproj"), "-c", "Release"]);
var assembly = Path.Combine(source, "bin/Fixture.dll");
var spanFieldsType = Assembly.LoadFile(assembly).GetType("SpanFields", throwOnError: true)!;
var readAfterWrite = spanFieldsType.GetMethod("ReadAfterWrite")!.CreateDelegate<Func<byte[], byte, byte>>();
if (readAfterWrite([0, 1, 2], 57) != 57)
{
    throw new InvalidOperationException("The compiled field reader lost the write through the array alias.");
}
// The runtime traces a span field's reference, so the query cannot fold to false for its owner.
if (!spanFieldsType.GetMethod("HolderReferences")!.CreateDelegate<Func<bool>>()())
{
    throw new InvalidOperationException("The runtime no longer reports a span field owner as holding references.");
}

var spanManifest = Path.Combine(directory, "span-field-manifest.json");
var spanReport = Path.Combine(directory, "span-field-report.json");
File.WriteAllText(spanManifest, JsonSerializer.Serialize(new
{
    entries = new[]
    {
        new { signature = "SpanFields::ReadAfterWrite(System.Byte[],System.Byte)", profile = "scalar" },
        new { signature = "SpanFields::FirstByte(System.Byte[])", profile = "scalar" },
        new { signature = "SpanFields::FirstInt(System.Int32[])", profile = "scalar" },
        new { signature = "SpanFields::HolderReferences()", profile = "scalar" },
        new { signature = "SpanFields::ShadeCount(ShadeHolder&)", profile = "scalar" },
        new { signature = "SpanFields::PointCount(PointHolder&)", profile = "scalar" },
        new { signature = "SpanFields::Forge(System.Byte[])", profile = "scalar" },
        new { signature = "SpanFields::Disguise(System.Byte[],Raw16)", profile = "scalar" },
        new { signature = "SpanFields::ReadAt(System.IntPtr)", profile = "scalar" }
    }
}));
Run(["dotnet", ExtractorPath, "blockers", assembly, "--manifest", spanManifest, "--output", spanReport]);
var spanResult = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(spanReport));
var spanBlockers = spanResult.GetProperty("blockers").EnumerateArray().ToArray();
var spanEntries = spanResult.GetProperty("entries").EnumerateArray().ToArray();
JsonElement ByValueBlocker(string owner) => spanBlockers.Single(blocker =>
    blocker.GetProperty("construct").GetString() == "Unsupported by-value struct with span fields: " + owner);
// The query has no model for a span field owner, so the entry that asks it is blocked.
var holderQuery = spanBlockers.FirstOrDefault(blocker =>
    blocker.GetProperty("construct").GetString() == "Unsupported reference-content query type: SpanHolder");
if (holderQuery.ValueKind == JsonValueKind.Undefined || !spanEntries[3].GetProperty("blockers").EnumerateArray()
        .Any(id => id.GetString() == holderQuery.GetProperty("id").GetString()))
{
    throw new InvalidOperationException("The reference-content query of a span field owner must be refused.");
}
if (spanResult.GetProperty("counts").GetProperty("blocked").GetInt32() != 5 ||
    spanEntries[0].GetProperty("status").GetString() != "admitted" ||
    spanEntries[4].GetProperty("status").GetString() != "admitted")
{
    throw new InvalidOperationException("A span field owner built in place must be admitted.");
}
// Lean gives a span of structs no field type, so admission refuses the field instead of every access to it.
var pointField = spanBlockers.FirstOrDefault(blocker => blocker.GetProperty("construct").GetString() ==
    "Unsupported span field: System.Span`1<Point> PointHolder::Points");
if (pointField.ValueKind == JsonValueKind.Undefined || !spanEntries[5].GetProperty("blockers").EnumerateArray()
        .Any(id => id.GetString() == pointField.GetProperty("id").GetString()))
{
    throw new InvalidOperationException("A span field over a struct element must be refused at admission.");
}

// The admitted owner's home reserves the span field, which its layout row tags by element width.
var spanExtraction = Path.Combine(directory, "span-field-extraction");
Run(["dotnet", ExtractorPath, "extract", assembly, "SpanFields::ReadAfterWrite(System.Byte[],System.Byte)",
    spanExtraction]);
var spanLean = File.ReadAllText(Path.Combine(spanExtraction, "Extracted.lean"));
if (!spanLean.Contains("#[⟨layout0, 8, [⟨0, 1, false⟩]⟩]", StringComparison.Ordinal) ||
    !spanLean.Contains("{ type := (.span 1 false), offset := none }", StringComparison.Ordinal))
{
    throw new InvalidOperationException("The span field must be a reserved slot of its owner's home.");
}

// An enum span field's address is the by-reference enum span kind that get_Length takes as receiver.
var shadeExtraction = Path.Combine(directory, "span-field-enum");
Run(["dotnet", ExtractorPath, "extract", assembly, "SpanFields::ShadeCount(ShadeHolder&)", shadeExtraction]);
var shadeStates = File.ReadAllLines(Path.Combine(shadeExtraction, "Extracted.lean"))
    .Single(line => line.StartsWith("def method0ScalarStates", StringComparison.Ordinal));
if (!shadeStates.Contains("name := name!\"Shade\" } .unsigned8) true true]", StringComparison.Ordinal))
{
    throw new InvalidOperationException("An enum span field's address must carry its span's kind: " + shadeStates);
}

// Returning the field through a ref local emits ldflda followed by ldobj of the same span type.
var copyField = Path.Combine(directory, "span-field-copy");
Run(["dotnet", ExtractorPath, "extract", assembly, "SpanFields::CopyField(SpanHolder&)", copyField]);
Run(["dotnet", ExtractorPath, "check", copyField]);

// The closed generic constructions use typed temporaries and copy into typed locals.
if (spanEntries[1].GetProperty("status").GetString() != "admitted" ||
    spanEntries[2].GetProperty("status").GetString() != "admitted")
{
    throw new InvalidOperationException("Both closed single-span holders must be constructible by value.");
}

// A span field owner read from or written to bytes, or cast to or from them, would carry its span references as bytes.
var snapshotCalls = ByValueBlocker("SpanHolder").GetProperty("sites").EnumerateArray()
    .Select(site => site.GetProperty("instruction").GetString()!).ToArray();
foreach (var transfer in new[]
{
    "Unsafe::ReadUnaligned<SpanHolder>", "Unsafe::WriteUnaligned<SpanHolder>", "Unsafe::Read<SpanHolder>",
    "Unsafe::BitCast<SpanHolder,Raw16>", "Unsafe::BitCast<Raw16,SpanHolder>"
})
{
    if (!snapshotCalls.Any(site => site.Contains(transfer, StringComparison.Ordinal)))
        throw new InvalidOperationException(
            "A byte transfer or cast of a span field owner must be refused: " + transfer);
}
if (!spanEntries.Skip(6).All(entry => entry.GetProperty("status").GetString() == "blocked"))
{
    throw new InvalidOperationException("An entry moving a span field owner as bytes must be blocked.");
}

int LineOf(string text) => fixture.Split('\n').Select((line, index) => (line, index)).Single(l => l.line.Contains(text)).index + 1;

var manifest = Path.Combine(directory, "manifest.json");
File.WriteAllText(manifest, JsonSerializer.Serialize(new
{
    entries = new object[]
    {
        new { signature = "Fixture::Admitted(ulong,ulong)", profile = "scalar" },
        new { signature = "Fixture::First(int)", profile = "scalar" },
        new { signature = "Fixture::Second(int)", profile = "scalar" },
        new { signature = "Fixture::Excluded(ulong,ulong)", profile = "scalar" },
        new { signature = "Fixture::Excluded(ulong,ulong)", profile = "x64-v3" },
        new { signature = "Fixture::Missing(int)", profile = "scalar" },
        new { signature = "Fixture::Admitted(ulong,ulong)", profile = "x64-unknown" },
        new { signature = "Fixture::External(int)", profile = "scalar" },
        new { signature = "Fixture::Size()", profile = "scalar", typeArguments = new[] { "Pair" } },
        new { signature = "Fixture::Size()", profile = "scalar", typeArguments = new[] { "System.String" } },
        new { signature = "Fixture::Size()", profile = "scalar", typeArguments = "Pair" },
        new { signature = "Counter::Add(int)", profile = "scalar" },
        new { signature = "Signatures::Measure(object,int)", profile = "scalar" },
        new { signature = "Point::set_X(int)", profile = "scalar" },
        new { signature = "Cell`1::Twice(int)", profile = "scalar" },
        new { signature = "Seeded::.cctor()", profile = "scalar" },
        new { signature = "Views::Peek(int)", profile = "scalar" },
        new { signature = "Fixture::Excluded(ulong,ulong)", profile = "scalar" }
    }
}));
var report = Path.Combine(directory, "blockers.json");
var summary = Run(["dotnet", ExtractorPath, "blockers", assembly, "--manifest", manifest, "--output", report]);
var json = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(report));
var entries = json.GetProperty("entries").EnumerateArray().ToArray();
var blockers = json.GetProperty("blockers").EnumerateArray().ToArray();
// A chain names its methods by index into its own report's method table.
string[] MethodNames(JsonElement report) =>
    [.. report.GetProperty("methods").EnumerateArray().Select(method => method.GetString()!)];
var methodNames = MethodNames(json);
var checks = 0;

void Require(bool condition, string message)
{
    if (!condition) throw new InvalidOperationException(message + "\n" + summary + "\n" + File.ReadAllText(report));
    checks++;
}
string[] Ids(int index) => entries[index].GetProperty("blockers").EnumerateArray().Select(e => e.GetString()!).ToArray();

string[] expected = ["admitted", "blocked", "blocked", "admitted", "blocked", "notChecked", "notChecked", "blocked",
    "admitted", "notChecked", "notChecked", "blocked", "blocked", "admitted", "blocked", "blocked", "blocked",
    "admitted"];
Require(entries.Select(e => e.GetProperty("status").GetString()).SequenceEqual(expected), "Wrong entry classification");
Require(entries[8].GetProperty("documentationId").GetString() == "M:Fixture.Size``1" &&
    entries[8].GetProperty("typeArguments")[0].GetString() == "Pair",
    "Generic admission must identify the original definition and keep its closed arguments");
Require(entries[0].GetProperty("method").GetString() == "System.UInt64 Fixture::Admitted(System.UInt64,System.UInt64)" &&
    entries[0].GetProperty("reachableMethods").GetInt32() == 1 &&
    entries[0].GetProperty("decodedMethods").EnumerateArray().Select(method => method.GetString())
        .SequenceEqual([entries[0].GetProperty("method").GetString()]),
    "Admitted entry lost its resolved or extracted method");


// Validation continues past the first construct, and each construct is one blocker however many sites and entries reach it.
const string helper = "System.Int32 Fixture::Helper(System.Int32)";
const string excluded = "System.UInt64 Fixture::Excluded(System.UInt64,System.UInt64)";
JsonElement Blocker(string construct) => blockers.Single(b => b.GetProperty("construct").GetString() == construct);
string[] Reached(JsonElement blocker, string[]? names = null) => blocker.GetProperty("entries").EnumerateArray()
    .Select(e => e.GetProperty("profile").GetString() + " " + string.Join(" -> ",
        e.GetProperty("chains").EnumerateArray().Single().EnumerateArray()
            .Select(m => (names ?? methodNames)[m.GetInt32()])))
    .Order(StringComparer.Ordinal).ToArray();
string Id(JsonElement blocker) => blocker.GetProperty("id").GetString()!;
Require(blockers.Select(b => b.GetProperty("construct").GetString()).Order(StringComparer.Ordinal)
    .SequenceEqual([
        "Rejected external call: System.Int32 System.Environment::get_ProcessorCount()",
        "Rejected external call: System.Int32 System.Environment::get_TickCount()",
        "Rejected external call: System.Int32 System.GC::GetGeneration(System.Object)",
        "Unsupported instruction: newarr System.Decimal",
        "Unsupported instruction: newarr System.Double",
        "Unsupported instruction: newarr System.Single",
        "Unsupported method metadata: member of an open generic type",
        "Unsupported static field load: System.Int32 Views::value",
        "Unsupported static field store: stsfld System.Int32 Seeded::Seed",
        "Unsupported static field store: stsfld System.Int32 Views::value",
        "Unsupported static initialisation: static constructors are never extracted",
        "Unsupported type: System.Object"]),
    "Expected one blocker per unsupported construct");
var allocation = Blocker("Unsupported instruction: newarr System.Single");
var generation = Blocker("Rejected external call: System.Int32 System.GC::GetGeneration(System.Object)");
Require(Reached(allocation).SequenceEqual([
    $"scalar System.Int32 Fixture::First(System.Int32) -> {helper}",
    $"scalar System.Int32 Fixture::Second(System.Int32) -> {helper}"]), "Wrong call chains: " + string.Join("; ", Reached(allocation)));
Require(Reached(generation).SequenceEqual([
    $"scalar System.Int32 Fixture::First(System.Int32) -> {helper}",
    $"scalar System.Int32 Fixture::Second(System.Int32) -> {helper}",
    $"x64-v3 {excluded}"]),
    "GetGeneration not shared across methods and profiles: " + string.Join("; ", Reached(generation)));
Require(generation.GetProperty("sites").EnumerateArray().Select(s => s.GetProperty("method").GetString())
    .Order(StringComparer.Ordinal)
    .SequenceEqual([helper, excluded]), "GetGeneration sites not kept per method");
Require(Ids(1).Order(StringComparer.Ordinal)
    .SequenceEqual(new[] { Id(allocation), Id(generation) }.Order(StringComparer.Ordinal)) &&
    Ids(1).SequenceEqual(Ids(2)), "Entries do not share the Helper blockers");

// The exact instruction, its offset and the PDB location name the construct.
var site = allocation.GetProperty("sites").EnumerateArray().Single();
var instruction = site.GetProperty("instruction").GetString()!;
Require(site.GetProperty("method").GetString() == helper &&
    instruction == $"IL_{site.GetProperty("ilOffset").GetInt32():x4}: newarr System.Single" &&
    site.GetProperty("message").GetString() == "Unsupported instruction: " + instruction, "Wrong blocking instruction: " + instruction);
Require(site.GetProperty("source").GetString()!.StartsWith(
    $"Fixture.cs:{LineOf("new float[x]")}:", StringComparison.Ordinal),
    "Wrong source location: " + site.GetProperty("source"));

// The AVX2 branch is folded away under scalar and reported only where the profile makes it live.
Require(Ids(3).Length == 0, "Excluded branch reported under the scalar profile");
var live = Blocker("Unsupported instruction: newarr System.Double");
var liveSite = live.GetProperty("sites").EnumerateArray().Single();
Require(Ids(4).Order(StringComparer.Ordinal)
    .SequenceEqual(new[] { Id(live), Id(generation) }.Order(StringComparer.Ordinal)) &&
    Reached(live).SequenceEqual([$"x64-v3 {excluded}"]) && liveSite.GetProperty("method").GetString() == excluded &&
    liveSite.GetProperty("source").GetString()!.StartsWith($"Fixture.cs:{LineOf("Avx2.IsSupported")}:", StringComparison.Ordinal),
    "Live AVX2 branch not reported");

// An unmodelled overload is named once at its call; the call is not reported again as untranslatable.
var external = Blocker("Rejected external call: System.Int32 System.Environment::get_ProcessorCount()");
var call = external.GetProperty("sites").EnumerateArray().Single();
Require(Ids(7).SequenceEqual([Id(external)]) && Reached(external).SequenceEqual(["scalar System.Int32 Fixture::External(System.Int32)"]) &&
    call.GetProperty("instruction").GetString() == $"IL_{call.GetProperty("ilOffset").GetInt32():x4}: call System.Int32 System.Environment::get_ProcessorCount()" &&
    call.GetProperty("source").GetString()!.StartsWith($"Fixture.cs:{LineOf("ProcessorCount")}:", StringComparison.Ordinal),
    "Unmodelled call not reported at its site");
Require(!blockers.Any(b => b.GetProperty("construct").GetString()!.StartsWith("Unsupported or unresolved call", StringComparison.Ordinal)),
    "Rejected call reported again by translation");
Require(entries[5].GetProperty("reason").GetString()!.Contains("No method matches selector"), "Bad signature lacks its reason");
Require(entries[6].GetProperty("reason").GetString()!.Contains("Unknown execution profile"), "Bad profile lacks its reason");
// A generic entry closes over a value type of its own module, and the report keeps the type arguments.
Require(entries[8].GetProperty("typeArguments").EnumerateArray().Select(e => e.GetString()).SequenceEqual(["Pair"]) &&
    summary.Contains("Fixture::Size<Pair>()"), "Closed generic entry lost its type arguments");
Require(entries[9].GetProperty("reason").GetString()!.Contains("Closed entry type arguments require"),
    "Reference type argument not rejected at selection");
Require(entries[10].GetProperty("reason").GetString()!.Contains("`typeArguments` must be an array"),
    "Malformed type arguments accepted");
Require(summary.Contains("5 admitted, 9 blocked, 4 not checked") && summary.Contains("nothing here is proved") &&
    !summary.Contains("verified", StringComparison.OrdinalIgnoreCase), "Summary overstates or misses counts");
// A rejected signature or receiver does not hide the body: its unsupported instruction is reported too.
string[] Constructs(int index) => Ids(index).Select(id => blockers.Single(b => Id(b) == id)
    .GetProperty("construct").GetString()!).ToArray();
var decimals = Blocker("Unsupported instruction: newarr System.Decimal");
Require(Constructs(12).Order(StringComparer.Ordinal).SequenceEqual(
    ["Unsupported instruction: newarr System.Decimal", "Unsupported type: System.Object"]) &&
    decimals.GetProperty("sites").EnumerateArray().Any(s =>
        s.GetProperty("method").GetString() == "System.Int32 Signatures::Measure(System.Object,System.Int32)"),
    "Rejected signature hid the body's blockers: " + string.Join("; ", Constructs(12)));
var metadataSite = Blocker("Unsupported type: System.Object").GetProperty("sites")[0];
Require(metadataSite.GetProperty("symbolStatus").GetString() == "noInstruction" &&
    metadataSite.GetProperty("sourceSpan").ValueKind == JsonValueKind.Null,
    "Method metadata must not acquire a location at the first instruction");
// A non-virtual method of an admitted class is blocked only by its body.
Require(Constructs(11).SequenceEqual(["Unsupported instruction: newarr System.Decimal"]),
    "Class receiver was blocked or hid the body's blockers: " + string.Join("; ", Constructs(11)));
// A `ref readonly` return is an admitted shape, so only the entry's body blocks it.
Require(Constructs(16).Order(StringComparer.Ordinal).SequenceEqual([
        "Unsupported instruction: newarr System.Decimal",
        "Unsupported static field load: System.Int32 Views::value",
        "Unsupported static field store: stsfld System.Int32 Views::value"]) &&
    entries[16].GetProperty("method").GetString()!.EndsWith("Views::Peek(System.Int32)", StringComparison.Ordinal),
    "Readonly return blocked by more than its body: " + string.Join("; ", Constructs(16)));
Require(Constructs(14).Contains("Unsupported method metadata: member of an open generic type") &&
    !Constructs(14).Contains("Contract method requires an exact closed generic instantiation.") &&
    Constructs(14).Contains("Unsupported instruction: newarr System.Decimal"),
    "Open generic member not analysed past its shape: " + string.Join("; ", Constructs(14)));
// A static constructor is reported as itself, not again as its owner's static initialisation.
Require(Constructs(15).Count(c => c.StartsWith("Unsupported static initialisation", StringComparison.Ordinal)) == 1,
    "Static constructor reported twice: " + string.Join("; ", Constructs(15)));

// `admitted` means exactly that `extract` succeeds, so every well-formed entry is also extracted.
var manifestEntries = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(manifest)).GetProperty("entries")
    .EnumerateArray().ToArray();
for (var index = 0; index < entries.Length; index++)
{
    var entry = manifestEntries[index];
    string[]? typeArguments = !entry.TryGetProperty("typeArguments", out var listed) ? [] :
        listed.ValueKind == JsonValueKind.Array ? [.. listed.EnumerateArray().Select(a => a.GetString()!)] : null;
    if (typeArguments is null) continue;
    var output = Path.Combine(directory, "extract", index.ToString(System.Globalization.CultureInfo.InvariantCulture));
    var extracted = Execute(["dotnet", ExtractorPath, "extract", assembly, entry.GetProperty("signature").GetString()!,
        output, entry.GetProperty("profile").GetString()!,
        .. typeArguments.SelectMany(argument => new[] { "--type-argument", argument })]);
    Require((extracted.Code == 0) == (entries[index].GetProperty("status").GetString() == "admitted"),
        $"Entry {index} is {entries[index].GetProperty("status")} but extract exited {extracted.Code}:\n" +
        extracted.Output);
    if (extracted.Code != 0) continue;
    using var identity = JsonDocument.Parse(File.ReadAllBytes(Path.Combine(output, "identity.json")));
    var profile = identity.RootElement.GetProperty("profile");
    Require(entries[index].GetProperty("methodToken").GetInt32() ==
        identity.RootElement.GetProperty("methods")[0].GetProperty("token").GetInt32() &&
        entries[index].GetProperty("profileSha256").GetString() == ContentKey(JsonSerializer.Serialize(profile)),
        $"Entry {index} selected a different token or profile from standalone extraction");
    var methods = identity.RootElement.GetProperty("methods").EnumerateArray()
        .Select(method => method.GetProperty("signature").GetString());
    Require(entries[index].GetProperty("decodedMethods").EnumerateArray()
        .Select(method => method.GetString()).SequenceEqual(methods),
        $"Entry {index} decoded different methods in the report and standalone extraction");
}
// An admission report is a query. With no usable temporary directory it admits the entries `extract` accepts, also
// under a profile file, and writes only the report.
var queryDirectory = Path.Combine(directory, "Query");
if (Directory.Exists(queryDirectory)) Directory.Delete(queryDirectory, recursive: true);
Directory.CreateDirectory(queryDirectory);
var unusable = Path.Combine(queryDirectory, "temporary");
File.WriteAllText(unusable, "A file here fails every attempt to create a directory below it.");
using (var identity = JsonDocument.Parse(File.ReadAllBytes(Path.Combine(directory, "extract", "0", "identity.json"))))
    File.WriteAllText(Path.Combine(queryDirectory, "profile.json"), JsonSerializer.Serialize(
        identity.RootElement.GetProperty("profile").EnumerateObject().ToDictionary(
            property => JsonNamingPolicy.CamelCase.ConvertName(property.Name), property => property.Value)));
var queryManifest = Path.Combine(queryDirectory, "manifest.json");
File.WriteAllText(queryManifest, JsonSerializer.Serialize(new
{
    entries = new[] { "scalar", "@profile.json" }.Select(profile =>
        new { signature = "Fixture::Admitted(ulong,ulong)", profile })
}));
// Files that an earlier failing run left beside the assembly must not fail this one.
var extractedFiles = new[] { "Extracted.lean", "identity.json", "Symbols.lean" }
    .Select(name => Path.Combine(Path.GetDirectoryName(assembly)!, name)).ToArray();
foreach (var path in extractedFiles) File.Delete(path);
var query = Execute(["dotnet", ExtractorPath, "blockers", assembly, "--manifest", queryManifest],
    environment: new Dictionary<string, string>
    {
        ["TEMP"] = unusable, ["TMP"] = unusable, ["TMPDIR"] = unusable, ["DOTNET_EnableDiagnostics"] = "0"
    });
Require(query.Code == 0, "An admission report needs a temporary directory:\n" + query.Output);
var queryResult = JsonSerializer.Deserialize<JsonElement>(File.ReadAllBytes(Path.Combine(queryDirectory,
    "blockers.json")));
Require(queryResult.GetProperty("counts").GetProperty("admitted").GetInt32() == 2 &&
    Directory.GetFileSystemEntries(queryDirectory).Select(path => Path.GetFileName(path)).Order(StringComparer.Ordinal)
        .SequenceEqual(["blockers.json", "manifest.json", "profile.json", "temporary"]) &&
    !extractedFiles.Any(File.Exists),
    "Confirming an admitted entry wrote files: " + queryResult);
// A matching PDB may fail only when the method's debug information is read during extraction.
var badDirectory = Directory.CreateDirectory(Path.Combine(directory, "BrokenDocument")).FullName;
var badAssembly = Path.Combine(badDirectory, "Fixture.dll");
File.Copy(assembly, badAssembly, overwrite: true);
var validSymbols = File.ReadAllBytes(Path.ChangeExtension(assembly, ".pdb"));
var staleSymbols = validSymbols.ToArray();
using (var provider = MetadataReaderProvider.FromPortablePdbStream(new MemoryStream(validSymbols)))
    staleSymbols[provider.GetMetadataReader().DebugMetadataHeader!.IdStartOffset] ^= 1;
var badManifest = Path.Combine(badDirectory, "manifest.json");
const string good = "Fixture::Admitted(ulong,ulong)";
void WriteSymbolManifest(string admitted, string blocked)
{
    File.WriteAllText(badManifest, JsonSerializer.Serialize(new
    {
        entries = new[] { admitted, blocked }.Select(signature => new { signature, profile = "scalar" })
    }));
}
void CheckSymbols(byte[]? bytes, string helperStatus, MethodBase? broken = null, string signature = good,
    string reason = "has an invalid document reference")
{
    WriteSymbolManifest(signature, "Fixture::First(int)");
    var pdb = Path.ChangeExtension(badAssembly, ".pdb");
    if (bytes is null) File.Delete(pdb);
    else File.WriteAllBytes(pdb, bytes);
    var output = Path.Combine(badDirectory, broken?.Name ?? helperStatus);
    var direct = Execute(["dotnet", ExtractorPath, "extract", badAssembly, signature, output]);
    Run(["dotnet", ExtractorPath, "blockers", badAssembly, "--manifest", badManifest]);
    var result = JsonSerializer.Deserialize<JsonElement>(
        File.ReadAllBytes(Path.Combine(badDirectory, "blockers.json")));
    var sites = result.GetProperty("blockers").EnumerateArray()
        .SelectMany(blocker => blocker.GetProperty("sites").EnumerateArray()).ToArray();
    var helperSite = sites.Single(item => item.GetProperty("method").GetString() == helper &&
        item.GetProperty("instruction").GetString() == instruction);
    var span = helperSite.GetProperty("sourceSpan");
    var matched = helperStatus == "matched";
    Require(helperSite.GetProperty("symbolStatus").GetString() == helperStatus &&
        (matched ? JsonElement.DeepEquals(span, site.GetProperty("sourceSpan")) : span.ValueKind == JsonValueKind.Null),
        "The callee's independent CIL diagnostic lost its location or symbol status: " + result);
    var outcome = result.GetProperty("entries")[0].GetProperty("status").GetString();
    if (broken is not null)
    {
        var row = MetadataTokens.GetRowNumber((MethodDefinitionHandle)MetadataTokens.Handle(broken.MetadataToken));
        var failed = sites.Single(item => item.GetProperty("methodToken").GetInt32() == broken.MetadataToken);
        var diagnostic = result.GetProperty("blockers").EnumerateArray().Single(item =>
            item.GetProperty("construct").GetString()!.StartsWith("Unreadable portable PDB", StringComparison.Ordinal));
        var chain = diagnostic.GetProperty("entries")[0].GetProperty("chains")[0].EnumerateArray()
            .Select(index => result.GetProperty("methods")[index.GetInt32()].GetString()).ToArray();
        Require(direct.Code == 1 && outcome == "blocked" &&
            chain[0] == result.GetProperty("entries")[0].GetProperty("method").GetString() &&
            chain[^1] == failed.GetProperty("method").GetString() &&
            failed.GetProperty("ilOffset").ValueKind == JsonValueKind.Null &&
            failed.GetProperty("instruction").ValueKind == JsonValueKind.Null &&
            failed.GetProperty("symbolStatus").GetString() == "unreadable" &&
            failed.GetProperty("sourceSpan").ValueKind == JsonValueKind.Null &&
            direct.Output.Contains(failed.GetProperty("message").GetString()!) &&
            direct.Output.Contains("Unreadable portable PDB") && direct.Output.Contains("Fixture.pdb") &&
            direct.Output.Contains("module Fixture.dll") &&
            direct.Output.Contains($"{broken.DeclaringType!.Name}::{broken.Name}(") &&
            direct.Output.Contains($"MethodDebugInformation row {row} {reason}") &&
            direct.Output.Contains("Next: Rebuild the assembly") && !direct.Output.Contains("Value cannot be null"),
            "Invalid symbols need the affected method and PDB diagnostic: " + direct.Output + result);
        return;
    }
    Require(direct.Code == 0 && outcome == "admitted" &&
        File.Exists(Path.Combine(output, "Symbols.lean")) == matched &&
        File.ReadAllText(Path.Combine(output, "Extracted.lean")) ==
            File.ReadAllText(Path.Combine(directory, "extract", "0", "Extracted.lean")),
        $"A {helperStatus} PDB changed ordinary extraction or admission: " + direct.Output + result);
}
CheckSymbols(validSymbols, "matched");
CheckSymbols(null, "missing");
CheckSymbols(staleSymbols, "stale");
CheckSymbols(validSymbols[..3], "unreadable");
var fixtureType = spanFieldsType.Assembly.GetType("Fixture")!;
var admittedMethod = fixtureType.GetMethod("Admitted")!;
var mappedMethod = fixtureType.GetMethod("Mapped")!;
var genericMethod = fixtureType.GetMethod("Identity", BindingFlags.Static | BindingFlags.NonPublic)!;
CheckSymbols(BlockerPdb.InvalidMethodRow(validSymbols, admittedMethod.MetadataToken), "matched", admittedMethod);
CheckSymbols(BlockerPdb.InvalidMethodRow(validSymbols, admittedMethod.MetadataToken, invalidBlob: true),
    "matched", admittedMethod, reason: "contains invalid debug information");
CheckSymbols(BlockerPdb.InvalidLastDocument(validSymbols, mappedMethod.MetadataToken),
    "matched", mappedMethod, "Fixture::Mapped(int)");
CheckSymbols(BlockerPdb.InvalidMethodRow(validSymbols, genericMethod.MetadataToken),
    "matched", genericMethod, "Fixture::Excluded(ulong,ulong)");
// Checking a static initializer reads both constructors without following ordinary call edges.
var singleton = fixtureType.Assembly.GetType("Singleton")!;
const string singletonEntry = "Singleton::Get(int)";
Run(["dotnet", ExtractorPath, "extract", assembly, singletonEntry, Path.Combine(badDirectory, "Singleton")]);
foreach (var constructor in new[] { singleton.TypeInitializer!, singleton.GetConstructor(Type.EmptyTypes)! })
    CheckSymbols(BlockerPdb.InvalidMethodRow(validSymbols, constructor.MetadataToken),
        "matched", constructor, singletonEntry);

void CheckDebugDirectory(string original, string admitted, string blocked, bool embedded,
    (string Assembly, string Manifest)? caller = null)
{
    WriteSymbolManifest(admitted, blocked);
    foreach (var (name, status, image) in BlockerPdb.DirectoryCases(original, embedded))
    {
        var folder = Directory.CreateDirectory(Path.Combine(badDirectory, (embedded ? "Embedded" : "File") + name));
        var dll = Path.Combine(folder.FullName, Path.GetFileName(original));
        File.WriteAllBytes(dll, image);
        if (!embedded) File.Copy(Path.ChangeExtension(original, ".pdb"), Path.ChangeExtension(dll, ".pdb"), true);
        var direct = Execute(["dotnet", ExtractorPath, "extract", dll, admitted, folder.FullName]);
        var report = Path.Combine(folder.FullName, "report.json");
        Run(["dotnet", ExtractorPath, "blockers", dll, "--manifest", badManifest, "--output", report]);
        var result = JsonSerializer.Deserialize<JsonElement>(File.ReadAllBytes(report));
        Require(direct.Code == 0 && direct.Output.Contains("Symbols: not read") &&
            (!embedded || direct.Output.Contains("embedded in ")) &&
            !File.Exists(Path.Combine(folder.FullName, "Symbols.lean")) &&
            result.GetProperty("symbols").GetString() == "none" &&
            result.GetProperty("entries")[0].GetProperty("status").GetString() == "admitted" &&
            result.GetProperty("entries")[1].GetProperty("status").GetString() == "blocked" &&
            result.GetProperty("blockers").EnumerateArray()
                .SelectMany(item => item.GetProperty("sites").EnumerateArray())
                .All(item => item.GetProperty("symbolStatus").GetString() == status),
            $"Unexpected symbol selection for {name}: " + direct.Output + result);
        if (caller is not { } root) continue;
        Run(["dotnet", ExtractorPath, "blockers", root.Assembly, "--manifest", root.Manifest,
            "--reference", dll, "--output", report]);
        var referenced = JsonSerializer.Deserialize<JsonElement>(File.ReadAllBytes(report));
        var callee = referenced.GetProperty("blockers").EnumerateArray().Single().GetProperty("sites")[0];
        Require(callee.GetProperty("assemblySha256").GetString() == Sha(dll) &&
            callee.GetProperty("symbolStatus").GetString() == status &&
            callee.GetProperty("sourceSpan").ValueKind == JsonValueKind.Null,
            $"A reference selected different symbols for {name}: " + referenced);
    }
}
CheckDebugDirectory(assembly, good, "Fixture::First(int)", embedded: false);

// The report groups the condition across methods; extract still names the method it stopped at.
var classInstance = Execute(["dotnet", ExtractorPath, "extract", assembly, "Counter::Add(int)",
    Path.Combine(directory, "extract", "class-instance"), "scalar"]);
Require(classInstance.Code != 0 && classInstance.Output.Contains("newarr System.Decimal") &&
    classInstance.Output.Contains("Method: System.Int32 Counter::Add(System.Int32)"),
    "extract no longer names the class instance method it rejects:\n" + classInstance.Output);

// MSBuild configuration names are case-insensitive, so a `-c release` build is a Release build.
string BuildAs(string configuration)
{
    var output = Path.Combine(directory, "configuration", configuration);
    Run(["dotnet", "build", Path.Combine(source, "Fixture.csproj"), "-c", configuration, "-o", output]);
    return Path.Combine(output, "Fixture.dll");
}
(int Code, string Output, string Stdout, string Stderr) ExtractAdmitted(string dll, string configuration) =>
    Execute(["dotnet", ExtractorPath, "extract", dll, "Fixture::Admitted(ulong,ulong)",
        Path.Combine(directory, "extract", configuration), "scalar"]);
var lowercase = ExtractAdmitted(BuildAs("release"), "release");
Require(lowercase.Code == 0, "A `-c release` build is rejected:\n" + lowercase.Output);
var debug = ExtractAdmitted(BuildAs("Debug"), "Debug");
Require(debug.Code != 0 && debug.Output.Contains("build configuration"),
    "A Debug build is accepted:\n" + debug.Output);

// A runtime-async body returns the awaited result under a task signature: refused as an entry and as a callee.
var asyncSource = Path.Combine(directory, "RuntimeAsync");
Directory.CreateDirectory(asyncSource);
File.WriteAllText(Path.Combine(asyncSource, "RuntimeAsync.csproj"), """
<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net11.0</TargetFramework><Optimize>true</Optimize>
<Features>runtime-async=on</Features></PropertyGroup></Project>
""");
File.WriteAllText(Path.Combine(asyncSource, "RuntimeAsync.cs"), """
using System.Threading.Tasks;

public static class Awaiting
{
    public static async ValueTask<long> Twice(long x) => x * 2;

    public static long Caller(long x) => Twice(x).Result;
}
""");
Run(["dotnet", "build", Path.Combine(asyncSource, "RuntimeAsync.csproj"), "-c", "Release"]);
var asyncAssembly = Path.Combine(asyncSource, "bin/RuntimeAsync.dll");
const int runtimeAsyncFlag = 0x2000;
using (var image = new System.Reflection.PortableExecutable.PEReader(File.OpenRead(asyncAssembly)))
{
    var metadata = System.Reflection.Metadata.PEReaderExtensions.GetMetadataReader(image);
    var twice = metadata.MethodDefinitions.Select(metadata.GetMethodDefinition)
        .Single(method => metadata.GetString(method.Name) == "Twice");
    Require(((int)twice.ImplAttributes & runtimeAsyncFlag) != 0, "The fixture's Twice is not a runtime-async method");
}
var asyncManifest = Path.Combine(directory, "runtime-async-manifest.json");
File.WriteAllText(asyncManifest, JsonSerializer.Serialize(new
{
    entries = new object[]
    {
        new { signature = "Awaiting::Twice(long)", profile = "scalar" },
        new { signature = "Awaiting::Caller(long)", profile = "scalar" }
    }
}));
var asyncReport = Path.Combine(directory, "runtime-async-blockers.json");
var asyncSummary = Run(["dotnet", ExtractorPath, "blockers", asyncAssembly, "--manifest", asyncManifest,
    "--output", asyncReport]);
var asyncJson = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(asyncReport));
const string twiceMethod = "System.Threading.Tasks.ValueTask`1<System.Int64> Awaiting::Twice(System.Int64)";
const string callerMethod = "System.Int64 Awaiting::Caller(System.Int64)";
var refusal = asyncJson.GetProperty("blockers").EnumerateArray()
    .Single(b => b.GetProperty("construct").GetString() == "Unsupported method metadata: runtime-async method");
var refusalSite = refusal.GetProperty("sites").EnumerateArray().Single();
Require(asyncJson.GetProperty("entries").EnumerateArray().All(e => e.GetProperty("status").GetString() == "blocked") &&
    refusalSite.GetProperty("method").GetString() == twiceMethod &&
    refusalSite.GetProperty("message").GetString()!.Contains("returns the awaited result, not the declared task") &&
    Reached(refusal, MethodNames(asyncJson))
        .SequenceEqual([$"scalar {callerMethod} -> {twiceMethod}", $"scalar {twiceMethod}"]),
    "Runtime-async method not refused as entry and callee:\n" + asyncSummary + "\n" + File.ReadAllText(asyncReport));
var asyncExtract = Execute(["dotnet", ExtractorPath, "extract", asyncAssembly, "Awaiting::Twice(long)",
    Path.Combine(directory, "extract", "runtime-async"), "scalar"]);
Require(asyncExtract.Code != 0 && asyncExtract.Output.Contains("Unsupported method metadata: runtime-async method"),
    "extract does not name the runtime-async refusal:\n" + asyncExtract.Output);

// Distinct arrays and sites are compared by content, while output keeps first discovery order.
var blockersType = Assembly.Load(File.ReadAllBytes(ExtractorPath)).GetType("Nethermind.LeanCIL.Blockers", true)!;
var findingType = blockersType.GetNestedType("Finding", BindingFlags.NonPublic)!;
var siteType = blockersType.GetNestedType("Site", BindingFlags.NonPublic)!;
const BindingFlags instanceMembers = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic;
object Construct(Type type, params object?[] values) => Activator.CreateInstance(type, instanceMembers,
    null, values, null)!;
var finding = Construct(findingType, "construct");
var add = findingType.GetMethod("Add", instanceMembers)!;
using var module = Mono.Cecil.ModuleDefinition.CreateModule("Sites", Mono.Cecil.ModuleKind.Dll);
void Add(int offset, string profile, string[] chain) => add.Invoke(finding,
    [Construct(siteType, "Method", offset, "op", "message", module, 1), "Entry", profile, chain]);
Add(1, "scalar", ["Entry", "ab", "c"]);
Add(1, "scalar", ["Entry", "ab", "c"]);
Add(1, "scalar", ["Entry", "a", "bc"]);
Add(2, "scalar", ["Entry", "ab", "c"]);
Add(1, "Scalar", ["Entry", "ab", "c"]);
var sites = (System.Collections.IList)findingType.GetProperty("Sites", instanceMembers)!.GetValue(finding)!;
var reaches = (System.Collections.IList)findingType.GetProperty("Entries", instanceMembers)!.GetValue(finding)!;
var reach = reaches[0]!;
var chains = (List<string[]>)reach.GetType().GetProperty("Chains", instanceMembers)!.GetValue(reach)!;
Require(sites.Count == 2 && reaches.Count == 2 && chains.Count == 2 &&
    chains[0].SequenceEqual(new[] { "Entry", "ab", "c" }) &&
    chains[1].SequenceEqual(new[] { "Entry", "a", "bc" }),
    "Blocker indexes lost content equality, profile case or chain order");

// LeanCIL's own assembly against its checked-in baseline, then the gate's decisions on altered baselines.
const string selfAdmission = "Tests/SelfAdmission.cs";
const string exampleAdmission = "Tests/ExampleAdmission.cs";
Run(["dotnet", "run", "--file", selfAdmission], streamOutput: true, progress: "Self-admission");
Run(["dotnet", "run", "--file", exampleAdmission], streamOutput: true, progress: "Example admission");
Run(holeCommand, streamOutput: true, progress: "Hole corpus");
var selfReport = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(At("artifacts/SelfAdmission/blockers.json")))
    .GetProperty("entries").EnumerateArray().ToArray();
// Source-named methods, so the gate's stable names equal the report's.
string? Existing(string status) => selfReport.FirstOrDefault(e => e.GetProperty("status").GetString() == status &&
    !e.GetProperty("signature").GetString()!.Contains('<'))
    is { ValueKind: JsonValueKind.Object } entry ? entry.GetProperty("signature").GetString() : null;
(int Code, string Output) Compare(string test, string[] lines)
{
    var path = Path.Combine(directory, "altered-baseline.txt");
    File.WriteAllLines(path, lines);
    var result = Execute(["dotnet", "run", "--file", test, "--", "--baseline", path, "--reuse-report"]);
    return (result.Code, result.Output);
}
(int Code, string Output) Gate(params string[] lines) => Compare(selfAdmission, lines);
var admittedMethods = selfReport.Where(e => e.GetProperty("status").GetString() == "admitted")
    .Select(e => e.GetProperty("signature").GetString()!).ToArray();
// Each admitted method is extracted; an admitted entry may also extract closed generic callees it reaches.
string[] Unextracted(IEnumerable<string> admitted, IEnumerable<string> extracted) =>
    [.. admitted.Except(extracted, StringComparer.Ordinal).Order(StringComparer.Ordinal)];
var extractedMethods = selfReport.Where(e => e.GetProperty("status").GetString() == "admitted")
    .SelectMany(e => e.GetProperty("decodedMethods").EnumerateArray()).Select(method => method.GetString()!);
var unextracted = Unextracted(admittedMethods, extractedMethods);
Require(unextracted.Length == 0,
    "Admitted self-admission methods were not extracted:\n" + string.Join('\n', unextracted));
Require(Unextracted(admittedMethods, extractedMethods.Where(method => method != admittedMethods[0]))
        .SequenceEqual([admittedMethods[0]]),
    "An admitted method that was not extracted went unreported");
// The admitted set passes; a lost admission fails, while renumbered closures, removed methods and gains pass.
var exact = Gate(admittedMethods);
Require(exact.Code == 0 && exact.Output.Contains("with no regressions"),
    "The scan's own admitted set failed the gate:\n" + exact.Output);
// Adding a member or a lambda renumbers the closures and lambdas after it; that alone must not fail the gate.
var renumbered = Gate([.. admittedMethods.Select(method =>
    method.Replace("<>c__DisplayClass", "<>c__DisplayClass9", StringComparison.Ordinal)
        .Replace(">b__", ">b__9", StringComparison.Ordinal))]);
Require(admittedMethods.Any(method => method.Contains("<>c__DisplayClass", StringComparison.Ordinal)) &&
    renumbered.Code == 0 && renumbered.Output.Contains("with no regressions"),
    "Renumbered closures failed the gate:\n" + renumbered.Output);
var blockedMethod = Existing("blocked")!;
var lostAdmission = Gate([.. admittedMethods, blockedMethod]);
Require(lostAdmission.Code != 0 && lostAdmission.Output.Contains("no longer admitted") &&
    lostAdmission.Output.Contains(blockedMethod), "Lost admission passed the gate:\n" + lostAdmission.Output);
const string gone = "System.Int32 Gone::Removed()";
var removedMethod = Gate([.. admittedMethods, gone]);
Require(removedMethod.Code == 0 && removedMethod.Output.Contains("Removed admitted methods:") &&
    removedMethod.Output.Contains(gone),
    "A removed admitted method failed the regression-only gate:\n" + removedMethod.Output);
if (admittedMethods.Length != 0)
{
    var unrecorded = Existing("admitted")!;
    var gained = Gate([.. admittedMethods.Where(method => method != unrecorded)]);
    Require(gained.Code == 0 && gained.Output.Contains("Gained admissions:") &&
        gained.Output.Contains(unrecorded),
        "A gained admission failed the regression-only gate:\n" + gained.Output);
}

// The same decisions on the examples' baseline, which names a profile before each method. The exact set comes from the
// scan itself, so drift of the checked-in baseline cannot change this result.
var exactExamples = Path.Combine(directory, "example-baseline.txt");
File.Delete(exactExamples);
Run(["dotnet", "run", "--file", exampleAdmission, "--", "--baseline", exactExamples, "--update", "--reuse-report"]);
var extractedExamples = File.ReadAllLines(exactExamples);
var exampleEntry = JsonSerializer.Deserialize<JsonElement>(
        File.ReadAllText(At("artifacts/ExampleAdmission/scalar-blockers.json")))
    .GetProperty("entries").EnumerateArray()
    .First(e => e.GetProperty("status").GetString() == "blocked" &&
        !e.GetProperty("signature").GetString()!.Contains('<'));
var lostExample = "scalar " + exampleEntry.GetProperty("signature").GetString();
var lostExtraction = Compare(exampleAdmission, [.. extractedExamples, lostExample]);
Require(lostExtraction.Code != 0 && lostExtraction.Output.Contains("are no longer extracted:\n" + lostExample),
    "A lost example method passed:\n" + lostExtraction.Output);
var goneExample = "scalar " + gone;
var gainedExample = extractedExamples[0];
var drifted = Compare(exampleAdmission, [.. extractedExamples.Skip(1), goneExample]);
var driftSummary = File.ReadAllText(At("artifacts/ExampleAdmission/summary-check.md"));
Require(drifted.Code == 0 && drifted.Output.Contains("PASS example admission:") &&
    driftSummary.Contains("Gained methods:") && driftSummary.Contains(gainedExample) &&
    driftSummary.Contains("Removed methods:") && driftSummary.Contains(goneExample),
    "A gained and a removed example method failed or went unreported:\n" + drifted.Output);

// Debug builds write to bin/Debug without overwriting bin/, and SelfAdmission refuses any non-Release assembly.
var releaseFixture = Path.Combine(source, "bin", "Fixture.dll");
var releaseFixtureHash = Sha(releaseFixture);
Run(["dotnet", "build", Path.Combine(source, "Fixture.csproj"), "-c", "Debug"]);
var debugFixture = Path.Combine(source, "bin", "Debug", "Fixture.dll");
Require(File.Exists(debugFixture) && Sha(releaseFixture) == releaseFixtureHash,
    "A Debug build overwrote or missed its separate bin/Debug output directory.");
var debugSelfAdmission = Execute(["dotnet", "run", "--file", selfAdmission, "--",
    "--assembly", debugFixture, "--reuse-report"]);
Require(debugSelfAdmission.Code != 0 &&
    debugSelfAdmission.Output.Contains("requires a Release build", StringComparison.Ordinal) &&
    debugSelfAdmission.Output.Contains("'Debug'", StringComparison.Ordinal),
    "SelfAdmission accepted a Debug assembly or omitted its configuration:\n" + debugSelfAdmission.Output);
// A volatile field is read and written under a `volatile.` prefix, which the single-threaded model gives no meaning:
// extraction stops at it and names the instruction, the method and the stage.
var volatileSource = Path.Combine(directory, "VolatileAssembly");
Directory.CreateDirectory(volatileSource);
File.WriteAllText(Path.Combine(volatileSource, "Volatile.csproj"),
    File.ReadAllText(Path.Combine(source, "Fixture.csproj")));
File.WriteAllText(Path.Combine(volatileSource, "Volatile.cs"), """
public sealed class Flag { public volatile int Raised; }
public static class Access
{
    public static int Read(Flag flag) => flag.Raised;
    public static void Write(Flag flag) { flag.Raised = 1; }
}
""");
Run(["dotnet", "build", Path.Combine(volatileSource, "Volatile.csproj"), "-c", "Release"]);
foreach (var (selector, method) in new[] { ("Access::Read(Flag)", "System.Int32 Access::Read(Flag)"),
    ("Access::Write(Flag)", "System.Void Access::Write(Flag)") })
{
    var refused = Execute(["dotnet", ExtractorPath, "extract", Path.Combine(volatileSource, "bin/Volatile.dll"),
        selector, Path.Combine(directory, "VolatileExtraction")]);
    Require(refused.Code != 0 && refused.Output.Contains("Unsupported instruction: IL_", StringComparison.Ordinal) &&
        refused.Output.Contains("volatile.", StringComparison.Ordinal) &&
        refused.Output.Contains("Method: " + method, StringComparison.Ordinal) &&
        refused.Output.Contains("Stage: metadata and CIL validation", StringComparison.Ordinal),
        "A volatile access was not refused with the unsupported-instruction message:\n" + refused.Output);
}
// A virtual call scans the classes of the image for subclasses of its slot. Resolving every class's base from
// disk makes that scan cost milliseconds per class, so four times the classes would cost four times as long.
const int FewClasses = 125;
const int ManyClasses = 500;
const int VirtualCallers = 100;
const double AllowedClassGrowth = 2.5;
double VirtualDispatchSeconds(int classes)
{
    var fixtureDirectory = Path.Combine(directory, "Dispatch" + classes);
    Directory.CreateDirectory(fixtureDirectory);
    File.WriteAllText(Path.Combine(fixtureDirectory, "Dispatch.csproj"), """
    <Project Sdk="Microsoft.NET.Sdk">
      <PropertyGroup><TargetFramework>net11.0</TargetFramework><Optimize>true</Optimize></PropertyGroup>
    </Project>
    """);
    // Each caller is blocked after its virtual call, so no extraction runs and the dispatch scan is the cost.
    File.WriteAllText(Path.Combine(fixtureDirectory, "Dispatch.cs"), string.Join('\n',
        ["public abstract class Shape { public abstract int Speak(); }",
         "public sealed class Circle : Shape { public override int Speak() => 1; }",
         .. Enumerable.Range(0, classes).Select(index =>
             $"public sealed class Bystander{index} {{ public int Value; }}"),
         "public static class Callers {",
         .. Enumerable.Range(0, VirtualCallers).Select(index =>
             $"    public static int Call{index}(Shape shape, int size) => shape.Speak() + new decimal[size].Length;"),
         "}"]));
    Run(["dotnet", "build", Path.Combine(fixtureDirectory, "Dispatch.csproj"), "-c", "Release"]);
    var callers = Path.Combine(fixtureDirectory, "callers.json");
    File.WriteAllText(callers, JsonSerializer.Serialize(new
    {
        entries = Enumerable.Range(0, VirtualCallers).Select(index =>
            new { signature = $"Callers::Call{index}(Shape,int)", profile = "scalar" })
    }));
    var seconds = double.MaxValue;
    for (var sample = 0; sample < 3; sample++)
    {
        var timer = System.Diagnostics.Stopwatch.StartNew();
        Run(["dotnet", ExtractorPath, "blockers", Path.Combine(fixtureDirectory, "bin/Dispatch.dll"),
            "--manifest", callers, "--output", Path.Combine(fixtureDirectory, "blockers.json")]);
        seconds = Math.Min(seconds, timer.Elapsed.TotalSeconds);
    }
    return seconds;
}
var fewClassesSeconds = VirtualDispatchSeconds(FewClasses);
var manyClassesSeconds = VirtualDispatchSeconds(ManyClasses);
Require(manyClassesSeconds <= fewClassesSeconds * AllowedClassGrowth,
    $"{VirtualCallers} virtual calls took {fewClassesSeconds:F1} s with {FewClasses} classes and " +
    $"{manyClassesSeconds:F1} s with {ManyClasses}; the limit is {AllowedClassGrowth} times as long.");
// A regex runner reads fields of its platform base class. Each reference to that class must resolve to one
// definition, so the body is blocked by its unsupported constructs rather than by an internal error.
var regexDirectory = Path.Combine(directory, "Regex");
Directory.CreateDirectory(regexDirectory);
File.WriteAllText(Path.Combine(regexDirectory, "Regex.csproj"), """
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net11.0</TargetFramework><Optimize>true</Optimize></PropertyGroup>
</Project>
""");
File.WriteAllText(Path.Combine(regexDirectory, "Patterns.cs"), """
using System.Text.RegularExpressions;

public static partial class Patterns
{
    [GeneratedRegex(@"\A[A-Za-z_][A-Za-z0-9_']*\z")]
    public static partial Regex Identifier { get; }
}
""");
Run(["dotnet", "build", Path.Combine(regexDirectory, "Regex.csproj"), "-c", "Release"]);
var regexAssembly = Path.Combine(regexDirectory, "bin/Regex.dll");
// The generated runner's type name carries a hash of the pattern, so it is read from the built assembly.
var runner = Run(["dotnet", ExtractorPath, "list", regexAssembly]).Split('\n').Select(line => line.Trim())
    .Single(line => line.EndsWith("/RunnerFactory/Runner::TryFindNextPossibleStartingPosition(" +
        "System.ReadOnlySpan`1<System.Char>)", StringComparison.Ordinal));
var runnerType = runner[(runner.IndexOf(' ', StringComparison.Ordinal) + 1)..
    runner.IndexOf("::", StringComparison.Ordinal)];
var regexManifest = Path.Combine(regexDirectory, "manifest.json");
File.WriteAllText(regexManifest, JsonSerializer.Serialize(new
{
    entries = new[] { new { signature = runner, profile = "scalar" } }
}));
var regexReport = Path.Combine(regexDirectory, "blockers.json");
Run(["dotnet", ExtractorPath, "blockers", regexAssembly, "--manifest", regexManifest, "--output", regexReport]);
var regexConstructs = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(regexReport)).GetProperty("blockers")
    .EnumerateArray().Select(blocker => blocker.GetProperty("construct").GetString()!).Order(StringComparer.Ordinal)
    .ToArray();
Require(regexConstructs.SequenceEqual([
        "Unsupported aggregate layout: System.Text.RegularExpressions.RegexRunner",
        "Unsupported class instance type: " + runnerType]),
    "The regex runner is not blocked by its own constructs: " + string.Join("; ", regexConstructs));

// Lean refuses a field operand no carried row positions at every pc, so a dead read of one blocks its method.
var unpinnedDirectory = Path.Combine(directory, "UnpinnedField");
var unpinnedLibrary = Path.Combine(unpinnedDirectory, "Lib");
var unpinnedApplication = Path.Combine(unpinnedDirectory, "App");
Directory.CreateDirectory(unpinnedLibrary);
Directory.CreateDirectory(unpinnedApplication);
File.WriteAllText(Path.Combine(unpinnedLibrary, "Lib.csproj"), """
<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net11.0</TargetFramework>
<AssemblyName>Unpinned.Lib</AssemblyName><Optimize>true</Optimize>
<EmbedUntrackedSources>false</EmbedUntrackedSources></PropertyGroup></Project>
""");
File.WriteAllText(Path.Combine(unpinnedLibrary, "Point.cs"), """
namespace Unpinned;
public struct Point { public int X; public int Y; }
public static class Flags { public static volatile int Signal; }
public static class Later
{
    public static int Size(int x)
    {
    #line 21 "Before.cs"
        var count = new decimal[x].Length;
    #line hidden
        count += 4;
    #line 45 "After.cs"
        return count;
    #line default
    }
}
""");
foreach (var name in new[] { "Alpha", "Bravo" })
{
    var folder = Directory.CreateDirectory(Path.Combine(unpinnedLibrary, name));
    File.WriteAllText(Path.Combine(folder.FullName, "Shared.cs"), $$"""
        namespace Unpinned;
        public static class {{name}}
        {
            public static int Size<T>(int x) where T : unmanaged => new float[x].Length;
        #line hidden
            public static int Hidden(int x) => new float[x].Length;
        }
        """);
}
File.WriteAllText(Path.Combine(unpinnedApplication, "App.csproj"), """
<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net11.0</TargetFramework>
<AssemblyName>Unpinned.App</AssemblyName><Optimize>true</Optimize><DebugType>embedded</DebugType>
<EmbedUntrackedSources>false</EmbedUntrackedSources></PropertyGroup>
<ItemGroup><ProjectReference Include="../Lib/Lib.csproj" /></ItemGroup></Project>
""");
File.WriteAllText(Path.Combine(unpinnedApplication, "Reader.cs"), """
using System.Runtime.Intrinsics.X86;
public static class Signals
{
    public static volatile int Local;
    public static int External(int x) => Avx2.IsSupported ? Unpinned.Flags.Signal : x;
    public static int Bare(int x) => Avx2.IsSupported ? Local : x;
}

public static class Reader
{
    public static Unpinned.Point Origin;
    public static int Both(int x) => Unpinned.Alpha.Size<int>(x) + Unpinned.Bravo.Size<int>(x);
    public static int Hidden(int x) => Unpinned.Alpha.Hidden(x);
    public static int Later(int x) => Unpinned.Later.Size(x);
    public static int Admitted(int x) => x;
    #line 42 "Mapped.cs"
    public static int Mapped(int x) => new double[x].Length;
    #line default

    public static int Read(int x)
    {
        if (Avx2.IsSupported) return Origin.Y;
        return x;
    }
}
""");
Run(["dotnet", "build", Path.Combine(unpinnedApplication, "App.csproj"), "-c", "Release"]);
var unpinnedAssembly = Path.Combine(unpinnedApplication, "bin/Unpinned.App.dll");
var unpinnedManifest = Path.Combine(unpinnedDirectory, "manifest.json");
File.WriteAllText(unpinnedManifest, JsonSerializer.Serialize(new
{
    entries = new[] { new { signature = "Reader::Read(int)", profile = "scalar" } }
}));
var unpinnedReport = Path.Combine(unpinnedDirectory, "blockers.json");
Run(["dotnet", ExtractorPath, "blockers", unpinnedAssembly, "--manifest", unpinnedManifest,
    "--output", unpinnedReport]);
const string UnpinnedConstruct = "Unsupported field access: System.Int32 Unpinned.Point::Y";
const string UnpinnedReason = "Its owner has no carried definition, so no metadata row gives the field's position.";
var unpinnedBlockers = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(unpinnedReport))
    .GetProperty("blockers").EnumerateArray().ToArray();
Require(unpinnedBlockers.Length == 1 &&
    unpinnedBlockers[0].GetProperty("construct").GetString() == UnpinnedConstruct &&
    unpinnedBlockers[0].GetProperty("sites")[0].GetProperty("message").GetString()!.Contains(UnpinnedReason,
        StringComparison.Ordinal),
    "A dead read of an unpinned struct's field is not blocked by that field: " + File.ReadAllText(unpinnedReport));
var unpinnedExtraction = Execute(["dotnet", ExtractorPath, "extract", unpinnedAssembly, "Reader::Read(int)",
    Path.Combine(unpinnedDirectory, "Extracted"), "scalar"]);
var refusedWithReason = unpinnedExtraction.Code != 0 &&
    unpinnedExtraction.Output.Contains(UnpinnedConstruct, StringComparison.Ordinal) &&
    unpinnedExtraction.Output.Contains(UnpinnedReason, StringComparison.Ordinal);
Require(refusedWithReason,
    "Extraction does not refuse the dead read with the blocker's diagnostic: " + unpinnedExtraction.Output);

// The field access is dead, so only extraction sees it. Its offset belongs to the referenced Reader.
var caller = Directory.CreateDirectory(Path.Combine(unpinnedDirectory, "Caller")).FullName;
File.WriteAllText(Path.Combine(caller, "Caller.csproj"), """
    <Project Sdk="Microsoft.NET.Sdk">
      <PropertyGroup><TargetFramework>net11.0</TargetFramework></PropertyGroup>
      <ItemGroup><ProjectReference Include="../App/App.csproj" /></ItemGroup>
    </Project>
    """);
File.WriteAllText(Path.Combine(caller, "Caller.cs"), """
    public static class Caller
    {
        public static int Call(int value) => Reader.Read(value);
        public static int External(int value) => Signals.External(value);
        public static int Bare(int value) => Signals.Bare(value);
    }
    """);
Run(["dotnet", "build", Path.Combine(caller, "Caller.csproj"), "-c", "Release"]);
File.WriteAllText(unpinnedManifest, """{"entries":[{"signature":"Caller::Call(int)","profile":"scalar"}]}""");
Run(["dotnet", ExtractorPath, "blockers", Path.Combine(caller, "bin/Caller.dll"), "--manifest", unpinnedManifest,
    "--reference", unpinnedAssembly, "--output", unpinnedReport]);
var deadReport = JsonSerializer.Deserialize<JsonElement>(File.ReadAllBytes(unpinnedReport));
var dead = deadReport.GetProperty("blockers").EnumerateArray().Single();
var deadSite = dead.GetProperty("sites")[0];
using var application = Mono.Cecil.ModuleDefinition.ReadModule(unpinnedAssembly);
var read = application.GetType("Reader").Methods.Single(method => method.Name == "Read");
Require(dead.GetProperty("construct").GetString() == UnpinnedConstruct &&
    deadSite.GetProperty("methodToken").GetInt32() == read.MetadataToken.ToInt32() &&
    deadSite.GetProperty("mvid").GetGuid() == application.Mvid &&
    deadSite.GetProperty("assemblySha256").GetString() == Sha(unpinnedAssembly) &&
    deadSite.GetProperty("instruction").GetString()!.Contains(": ldfld ", StringComparison.Ordinal) &&
    deadSite.GetProperty("source").GetString()!.StartsWith("Reader.cs:", StringComparison.Ordinal),
    "A dead field access in a callee must resolve against the callee's module: " + deadReport);

CheckDebugDirectory(unpinnedAssembly, "Reader::Admitted(int)", "Reader::Mapped(int)", embedded: true,
    caller: (Path.Combine(caller, "bin/Caller.dll"), unpinnedManifest));

// Keep the unpinned read prefixed. The carried FieldDef retains its modifier but loses the required prefix.
var bareRead = application.GetType("Signals").Methods.Single(method => method.Name == "Bare");
bareRead.Body.Instructions.Single(item => item.OpCode.Code == Mono.Cecil.Cil.Code.Volatile).OpCode =
    Mono.Cecil.Cil.OpCodes.Nop;
var modifiedAssembly = Path.Combine(unpinnedDirectory, "Unpinned.App.dll");
application.Write(modifiedAssembly);
using var modified = Mono.Cecil.ModuleDefinition.ReadModule(modifiedAssembly);
foreach (var (name, reason) in new[] { ("External", "Unsupported field access"),
    ("Bare", "Unsupported modified field access") })
{
    var callee = modified.GetType("Signals").Methods.Single(method => method.Name == name);
    var load = callee.Body.Instructions.Single(item => item.OpCode.Code == Mono.Cecil.Cil.Code.Ldsfld);
    var field = (Mono.Cecil.FieldReference)load.Operand;
    File.WriteAllText(unpinnedManifest, JsonSerializer.Serialize(new
    {
        entries = new[] { new { signature = $"Caller::{name}(int)", profile = "scalar" } }
    }));
    Run(["dotnet", ExtractorPath, "blockers", Path.Combine(caller, "bin/Caller.dll"), "--manifest", unpinnedManifest,
        "--reference", modifiedAssembly, "--output", unpinnedReport]);
    var result = JsonSerializer.Deserialize<JsonElement>(File.ReadAllBytes(unpinnedReport));
    var fieldBlocker = result.GetProperty("blockers").EnumerateArray().Single();
    var access = fieldBlocker.GetProperty("sites").EnumerateArray().Single();
    Require(field.FieldType is Mono.Cecil.RequiredModifierType &&
        result.GetProperty("entries")[0].GetProperty("status").GetString() == "blocked" &&
        fieldBlocker.GetProperty("construct").GetString() == $"{reason}: {field.FullName}" &&
        (name != "External" || access.GetProperty("message").GetString()!.Contains(UnpinnedReason)) &&
        access.GetProperty("assemblySha256").GetString() == Sha(modifiedAssembly) &&
        access.GetProperty("methodToken").GetInt32() == callee.MetadataToken.ToInt32() &&
        access.GetProperty("method").GetString() == callee.FullName &&
        access.GetProperty("ilOffset").GetInt32() == load.Offset &&
        access.GetProperty("instruction").GetString() == load.ToString(),
        $"Wrong blocker for a dead read of {field.FullName}: " + result);
}

// The two callees have the same short location. A site identifies the document in the callee's module.
var libraryPath = Path.Combine(unpinnedLibrary, "bin", "Unpinned.Lib.dll");
var library = Assembly.Load(File.ReadAllBytes(libraryPath));
var libraryPdb = Path.ChangeExtension(libraryPath, ".pdb");
var symbolBytes = File.ReadAllBytes(libraryPdb);
File.WriteAllText(unpinnedManifest, JsonSerializer.Serialize(new
{
    entries = new[] { "Both", "Hidden", "Admitted", "Mapped", "Later" }.Select(name =>
        new { signature = $"Reader::{name}(int)", profile = "scalar" })
}));
JsonElement LocateCallees()
{
    Run(["dotnet", ExtractorPath, "blockers", unpinnedAssembly, "--manifest", unpinnedManifest,
        "--reference", libraryPath, "--output", unpinnedReport]);
    return JsonSerializer.Deserialize<JsonElement>(File.ReadAllBytes(unpinnedReport));
}
static JsonElement[] AllocationSites(JsonElement result) => result.GetProperty("blockers").EnumerateArray()
    .Single(blocker => blocker.GetProperty("construct").GetString() == "Unsupported instruction: newarr System.Single")
    .GetProperty("sites").EnumerateArray().ToArray();
var located = LocateCallees();
var locatedSites = AllocationSites(located);
var documents = new HashSet<int>();
Require(locatedSites.Length == 3 && located.GetProperty("counts").GetProperty("admitted").GetInt32() == 1,
    "A pinned callee was not checked: " + located);
var mapped = located.GetProperty("blockers").EnumerateArray()
    .Single(item => item.GetProperty("construct").GetString() == "Unsupported instruction: newarr System.Double")
    .GetProperty("sites")[0];
var mappedSpan = mapped.GetProperty("sourceSpan");
Require(located.GetProperty("symbols").GetString() == "embedded portable PDB" &&
    mapped.GetProperty("symbolStatus").GetString() == "matched" &&
    mappedSpan.GetProperty("startLine").GetInt32() == 42 &&
    mappedSpan.GetProperty("path").GetString()!.EndsWith("Mapped.cs", StringComparison.Ordinal) &&
    mappedSpan.GetProperty("checksum").ValueKind == JsonValueKind.Null &&
    mappedSpan.GetProperty("checksumAlgorithm").ValueKind == JsonValueKind.Null,
    "A mapped document in an embedded PDB has no file checksum: " + mapped);
foreach (var name in new[] { "Alpha", "Bravo" })
{
    var callee = library.GetType("Unpinned." + name)!.GetMethod("Size")!;
    var location = locatedSites.Single(item => item.GetProperty("methodToken").GetInt32() == callee.MetadataToken);
    var span = location.GetProperty("sourceSpan");
    var document = Path.GetFullPath(Path.Combine(unpinnedLibrary, name, "Shared.cs"));
    Require(location.GetProperty("mvid").GetGuid() == library.ManifestModule.ModuleVersionId &&
        location.GetProperty("assemblyIdentity").GetString() == library.FullName &&
        location.GetProperty("assemblySha256").GetString() == Sha(libraryPath),
        "The blocker belongs to the referenced library: " + location);
    Require(location.GetProperty("symbolStatus").GetString() == "matched" &&
        location.GetProperty("source").GetString() == "Shared.cs:4:61" &&
        span.GetProperty("ilOffset").GetInt32() == 0 && location.GetProperty("ilOffset").GetInt32() > 0,
        "The short display and sequence point must refer to the failing instruction: " + location);
    Require(span.GetProperty("pdbId").GetString() is { Length: 40 } &&
        documents.Add(span.GetProperty("documentId").GetInt32()) &&
        span.GetProperty("path").GetString()!.Replace('\\', '/')
            .EndsWith($"/{name}/Shared.cs", StringComparison.Ordinal) &&
        span.GetProperty("checksumAlgorithm").GetGuid() == new Guid("8829d00f-11b8-4213-878b-770e8597ac16") &&
        span.GetProperty("checksum").GetString() == Sha(document),
        "The blocker must distinguish both Shared.cs documents: " + location);
}
var hidden = locatedSites.Single(item => item.GetProperty("method").GetString()!.Contains("::Hidden("));
Require(hidden.GetProperty("symbolStatus").GetString() == "noVisiblePoint" &&
    hidden.GetProperty("source").ValueKind == JsonValueKind.Null &&
    hidden.GetProperty("sourceSpan").ValueKind == JsonValueKind.Null, "Hidden code received a location: " + hidden);

// Changing only the library symbols cannot change admission or cause a fallback to the application's PDB.
void ExpectUnavailable(string status)
{
    var result = LocateCallees();
    Require(JsonElement.DeepEquals(result.GetProperty("entries"), located.GetProperty("entries")) &&
        AllocationSites(result).All(item => item.GetProperty("symbolStatus").GetString() == status &&
            item.GetProperty("source").ValueKind == JsonValueKind.Null &&
            item.GetProperty("sourceSpan").ValueKind == JsonValueKind.Null),
        $"Wrong symbol status or changed admission for {status}: {result}");
}
try
{
    var later = library.GetType("Unpinned.Later")!.GetMethod("Size")!;
    File.WriteAllBytes(libraryPdb, BlockerPdb.InvalidLastDocument(symbolBytes, later.MetadataToken));
    var corrupted = LocateCallees();
    var invalid = corrupted.GetProperty("blockers").EnumerateArray()
        .SelectMany(item => item.GetProperty("sites").EnumerateArray())
        .Single(item => item.GetProperty("method").GetString()!.Contains("Unpinned.Later::Size"));
    Require(JsonElement.DeepEquals(corrupted.GetProperty("entries"), located.GetProperty("entries")) &&
        invalid.GetProperty("ilOffset").GetInt32() > 0 &&
        invalid.GetProperty("symbolStatus").GetString() == "unreadable" &&
        invalid.GetProperty("sourceSpan").ValueKind == JsonValueKind.Null,
        "A later invalid sequence point must preclude a misleading location: " + invalid);
    File.Delete(libraryPdb);
    ExpectUnavailable("missing");
    File.Copy(Path.ChangeExtension(assembly, ".pdb"), libraryPdb);
    ExpectUnavailable("stale");
    File.WriteAllBytes(libraryPdb, [0, 1, 2]);
    ExpectUnavailable("unreadable");
    // Give two distinct Document rows the same path, leaving the PDB identifier intact.
    var duplicate = symbolBytes.ToArray();
    var segment = duplicate.AsSpan().IndexOf("Bravo"u8);
    Require(segment >= 0, "Missing Bravo path segment in the fixture PDB");
    "Alpha"u8.CopyTo(duplicate.AsSpan(segment));
    File.WriteAllBytes(libraryPdb, duplicate);
    var ambiguous = LocateCallees();
    var affected = AllocationSites(ambiguous).Where(item =>
        item.GetProperty("method").GetString()!.Contains("::Size")).ToArray();
    Require(JsonElement.DeepEquals(ambiguous.GetProperty("entries"), located.GetProperty("entries")) &&
        affected.Length == 2 && affected.All(item => item.GetProperty("symbolStatus").GetString() == "ambiguous" &&
            item.GetProperty("source").ValueKind == JsonValueKind.Null &&
            item.GetProperty("sourceSpan").ValueKind == JsonValueKind.Null),
        "Duplicate recorded paths must remain ambiguous: " + ambiguous);
}
finally { File.WriteAllBytes(libraryPdb, symbolBytes); }

// Each admitted entry is extracted again. Reading and hashing the whole image per entry makes that linear in the
// image, so doubling the methods of an image that grows with them would make admission four times as long.
const int FewAdmitted = 100;
const int ManyAdmitted = 200;
// A resource stands for the rest of an assembly, so the image grows with the methods without adding analysis.
const int PaddingPerMethod = 512 * 1024;
const double AllowedPerMethodGrowth = 1.25;
// One wall-clock run on a loaded machine varied by 1.6 times; the fastest of three tracks the work.
const int AdmissionRuns = 3;
double AdmissionSeconds(int methods)
{
    var fixtureDirectory = Path.Combine(directory, "Admission" + methods);
    Directory.CreateDirectory(fixtureDirectory);
    File.WriteAllText(Path.Combine(fixtureDirectory, "Admission.csproj"), """
    <Project Sdk="Microsoft.NET.Sdk">
      <PropertyGroup><TargetFramework>net11.0</TargetFramework><Optimize>true</Optimize></PropertyGroup>
      <ItemGroup><EmbeddedResource Include="padding.bin" /></ItemGroup>
    </Project>
    """);
    File.WriteAllBytes(Path.Combine(fixtureDirectory, "padding.bin"), new byte[methods * PaddingPerMethod]);
    File.WriteAllText(Path.Combine(fixtureDirectory, "Admission.cs"), string.Join('\n',
        ["public static class Admitted {",
         .. Enumerable.Range(0, methods).Select(index =>
             $"    public static ulong Add{index}(ulong x) => x + {index}UL;"),
         "}"]));
    Run(["dotnet", "build", Path.Combine(fixtureDirectory, "Admission.csproj"), "-c", "Release"]);
    var admissionManifest = Path.Combine(fixtureDirectory, "manifest.json");
    File.WriteAllText(admissionManifest, JsonSerializer.Serialize(new
    {
        entries = Enumerable.Range(0, methods).Select(index =>
            new { signature = $"Admitted::Add{index}(ulong)", profile = "scalar" })
    }));
    var admissionReport = Path.Combine(fixtureDirectory, "blockers.json");
    var seconds = double.MaxValue;
    for (var run = 0; run < AdmissionRuns; run++)
    {
        var timer = System.Diagnostics.Stopwatch.StartNew();
        Run(["dotnet", ExtractorPath, "blockers", Path.Combine(fixtureDirectory, "bin/Admission.dll"),
            "--manifest", admissionManifest, "--output", admissionReport]);
        seconds = Math.Min(seconds, timer.Elapsed.TotalSeconds);
    }
    var admitted = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(admissionReport)).GetProperty("counts")
        .GetProperty("admitted").GetInt32();
    Require(admitted == methods, $"{admitted} of {methods} padded fixture methods admitted");
    return seconds;
}
var fewAdmittedSeconds = AdmissionSeconds(FewAdmitted);
var manyAdmittedSeconds = AdmissionSeconds(ManyAdmitted);
Require(manyAdmittedSeconds <= fewAdmittedSeconds * 2 * AllowedPerMethodGrowth,
    $"Admitting {FewAdmitted} methods took {fewAdmittedSeconds:F1} s and {ManyAdmitted} took " +
    $"{manyAdmittedSeconds:F1} s; the limit is {2 * AllowedPerMethodGrowth} times as long.");
Console.WriteLine($"PASS {checks} admission report checks");
