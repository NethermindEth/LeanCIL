#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include MultiAssemblyFixture.cs
#:include DeepBinding.cs

using System.Buffers.Binary;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Text.Json;

using Program preparation = new();
preparation.EnsureExtractorBuilt();
MultiAssemblyFixture fixture = new("DeepCli");
// Reservations of verifies that run beside other checks, from peak private working sets measured on Windows: a
// rejected joint kernel replay replays each module separately (up to 19.1 GiB), a platform deep audit takes 4.9 GiB
// and any other verify's process tree up to 3.3 GiB.
const long SeparateReplayMemory = 20L << 30;
const long PlatformAuditMemory = 6L << 30;
const long VerifyMemory = 4L << 30;
const string DispatchOverrideCases = "Tests/StrictBinding/DispatchOverrideCases.lean";
const string TwoCatalogCases = "Tests/StrictBinding/TwoCatalogCases.lean";
const string ClassTestCases = "Tests/StrictBinding/ClassTestCases.lean";
const string ImportedLayoutCases = "Tests/StrictBinding/ImportedLayoutCases.lean";
const string AggregateLayoutCases = "Tests/StrictBinding/AggregateLayoutCases.lean";
const string StaticSiteCases = "Tests/StrictBinding/StaticSiteCases.lean";
var cli = args is [var executable] && !executable.StartsWith("--", StringComparison.Ordinal)
    ? new[] { Path.GetFullPath(executable) } : fixture.Cli;
if (args is ["--constraints"])
{
    CheckGenericConstraints();
    CheckForwardedConstraint();
    return;
}
if (args is ["--layouts"])
{
    CheckLayoutContent();
    return;
}
if (args is ["--dispatch"])
{
    CheckDispatchCatalogs();
    return;
}
if (args is ["--enums"])
{
    CheckEnumStorage();
    return;
}
if (args is ["--corelib" or "--corelib-claims", ..])
{
    if (args.Length != 2 || string.IsNullOrWhiteSpace(args[1]))
    {
        throw new ArgumentException($"{args[0]} requires exactly one runtime directory.");
    }
    CheckPinnedCoreLib(Path.GetFullPath(args[1]), args[0] == "--corelib");
    return;
}
if (args is ["--package"])
{
    CheckPackageEvidence();
    CheckArgumentPackage();
    return;
}

const string libName = "DeepCli.Library";
var lib = fixture.Build("Library", libName,
    "namespace MultiFixture; public static class Mix { public static ulong Step(ulong x) => x * 3 + 1; }");
var app = fixture.Build("Application", "DeepCli.Application",
    "namespace MultiFixture; public static class Application { " +
        "public static ulong Direct(ulong x) => Mix.Step(x) + 1; }",
    references: $"<Reference Include=\"{libName}\"><HintPath>{lib}</HintPath></Reference>");
var output = fixture.Artifact("Direct");
Run([.. cli, "extract", app, "MultiFixture.Application::Direct(System.UInt64)", output, "--reference", lib]);
var proof = At("Tests/MultiAssembly/Direct.lean");
string[] verify = [.. cli, "verify", output, "--proof", proof, "--theorem", "MultiAssemblyProof.correctness"];
var digestFile = Path.Combine(fixture.Root, "inputs.sha256");
var digests = Sha(app) + "  " + Path.GetRelativePath(fixture.Root, app) + "\n" +
    Sha(lib) + "  " + Path.GetRelativePath(fixture.Root, lib) + "\n";
File.WriteAllText(digestFile, digests);

// Each fixture carries the actual platform identity and public key. A forwarded object has an
// ExportedType and an AssemblyRef. A defined object has one physical Field row.
static void WritePlatformImage(string path, AssemblyName name, FieldAttributes field, AssemblyName? forward = null,
    AssemblyName? pairForward = null, bool definePair = false, bool reverseSlots = false,
    bool definitionKeyFlag = true, bool mathInterface = false, bool genericOwners = false)
{
    var rows = new MetadataBuilder();
    rows.AddModule(0, rows.GetOrAddString(name.Name + ".dll"), rows.GetOrAddGuid(Guid.Empty), default, default);
    rows.AddAssembly(rows.GetOrAddString(name.Name!), name.Version!, default,
        rows.GetOrAddBlob(name.GetPublicKey()!), definitionKeyFlag ? AssemblyFlags.PublicKey : 0,
        AssemblyHashAlgorithm.Sha1);
    var firstField = MetadataTokens.FieldDefinitionHandle(1);
    var firstMethod = MetadataTokens.MethodDefinitionHandle(1);
    rows.AddTypeDefinition(default, default, rows.GetOrAddString("<Module>"), default, firstField, firstMethod);
    var system = rows.GetOrAddString("System");
    var objectName = rows.GetOrAddString("Object");
    if (forward is null)
    {
        rows.AddTypeDefinition(TypeAttributes.Public, system, objectName, default, firstField, firstMethod);
        var signature = new BlobBuilder();
        new BlobEncoder(signature).Field().Type().Int32();
        rows.AddFieldDefinition(field, rows.GetOrAddString("Value"), rows.GetOrAddBlob(signature));
    }
    else
    {
        var target = rows.AddAssemblyReference(rows.GetOrAddString(forward.Name!), forward.Version!, default,
            rows.GetOrAddBlob(forward.GetPublicKeyToken()!), default, default);
        const TypeAttributes forwarder = (TypeAttributes)0x00200000;
        rows.AddExportedType(forwarder, system, objectName, target, 0);
    }
    if (pairForward is not null)
    {
        var mathFlags = mathInterface ? TypeAttributes.Interface | TypeAttributes.Abstract :
            TypeAttributes.Abstract | TypeAttributes.Sealed;
        var mathBase = mathInterface ? default : MetadataTokens.TypeDefinitionHandle(2);
        rows.AddTypeDefinition(TypeAttributes.Public | mathFlags, system, rows.GetOrAddString("Math"), mathBase,
            MetadataTokens.FieldDefinitionHandle(rows.GetRowCount(TableIndex.Field) + 1), firstMethod);
        var target = rows.AddAssemblyReference(rows.GetOrAddString(pairForward.Name!), pairForward.Version!, default,
            rows.GetOrAddBlob(pairForward.GetPublicKeyToken()!), default, default);
        rows.AddExportedType((TypeAttributes)0x00200000, system, rows.GetOrAddString("ValueTuple`2"), target, 0);
    }
    if (definePair)
    {
        var start = MetadataTokens.FieldDefinitionHandle(rows.GetRowCount(TableIndex.Field) + 1);
        var valueType = rows.AddTypeDefinition(TypeAttributes.Public, system, rows.GetOrAddString("ValueType"),
            MetadataTokens.TypeDefinitionHandle(2), start, firstMethod);
        var pair = rows.AddTypeDefinition(TypeAttributes.Public | TypeAttributes.Sealed, system,
            rows.GetOrAddString("ValueTuple`2"), valueType, start, firstMethod);
        for (var slot = 0; slot < 2; slot++)
        {
            var signature = new BlobBuilder();
            new BlobEncoder(signature).Field().Type().GenericTypeParameter(reverseSlots ? 1 - slot : slot);
            rows.AddFieldDefinition(FieldAttributes.Public, rows.GetOrAddString("Item" + (slot + 1)),
                rows.GetOrAddBlob(signature));
            rows.AddGenericParameter(pair, default, rows.GetOrAddString("T" + (slot + 1)), slot);
        }
    }
    if (genericOwners)
    {
        foreach (string type in new[] { "First`1", "Second`1" })
        {
            var owner = rows.AddTypeDefinition(TypeAttributes.Public, system, rows.GetOrAddString(type),
                MetadataTokens.TypeDefinitionHandle(2), MetadataTokens.FieldDefinitionHandle(2), firstMethod);
            rows.AddGenericParameter(owner, default, rows.GetOrAddString("T"), 0);
        }
    }
    var builder = new ManagedPEBuilder(PEHeaderBuilder.CreateLibraryHeader(),
        new MetadataRootBuilder(rows), new BlobBuilder());
    var bytes = new BlobBuilder();
    builder.Serialize(bytes);
    File.WriteAllBytes(path, bytes.ToArray());
}

// An entry without generic parameters must reject a decreasing owner in a pinned platform table.
void CheckGenericOwnerOrder(string reference)
{
    ReverseGenericOwners(reference);
    File.WriteAllText(digestFile, digests + Sha(reference) + "  " + Path.GetFileName(reference) + "\n");
    var run = ReservingMemory(SeparateReplayMemory,
        () => Execute([.. verify, "--deep-checks", digestFile, "--format", "json"]));
    var order = JsonSerializer.Deserialize<JsonElement>(run.Stdout).GetProperty("binding")
        .GetProperty("facts").EnumerateArray().Single(f => f.GetProperty("id").GetString() == "generic-constraints");
    const string expected = "unsortedTable 42 2";
    if (run.Code == 0 || File.Exists(Path.Combine(output, "verified.json")) ||
        order.GetProperty("status").GetString() != "failed" ||
        !order.GetProperty("reason").GetString()!.Contains(expected, StringComparison.Ordinal))
        throw new InvalidOperationException("Expected a GenericParam owner order failure at row 2: " + run.Output);
    Console.WriteLine("PASS a rehashed platform pin with reversed GenericParam owners fails at the second row");
}

// Swap both rows intact so the sorted bit, row count and individual declarations still match.
static void ReverseGenericOwners(string reference)
{
    var bytes = File.ReadAllBytes(reference);
    using (var pe = new PEReader(new MemoryStream(bytes)))
    {
        var metadata = pe.GetMetadataReader();
        const TableIndex table = TableIndex.GenericParam;
        if (metadata.GetTableRowCount(table) != 2) throw new InvalidOperationException("Expected two owners.");
        var offset = pe.PEHeaders.MetadataStartOffset + metadata.GetTableMetadataOffset(table);
        var size = metadata.GetTableRowSize(table);
        var first = bytes.AsSpan(offset, size);
        var second = bytes.AsSpan(offset + size, size);
        var saved = first.ToArray();
        second.CopyTo(first);
        saved.CopyTo(second);
    }
    File.WriteAllBytes(reference, bytes);
}

void CheckPlatformObject()
{
    var runtime = Assembly.Load("System.Runtime").GetName();
    var core = typeof(object).Assembly.GetName();
    var reference = Path.Combine(fixture.Root, "reference-image.dll");
    var definition = Path.Combine(fixture.Root, "definition.dll");
    var previous = Path.Combine(fixture.Root, "previous-version.dll");

    void Check(string expected, params (string File, AssemblyName Name)[] platforms)
    {
        var extra = File.Exists(previous) ? Sha(previous) + "  " + Path.GetFileName(previous) + "\n" : "";
        File.WriteAllText(digestFile, digests + extra + string.Concat(platforms.Select(p =>
            Sha(p.File) + "  " + Path.GetFileName(p.File) + "\n")));
        var result = ReservingMemory(expected == "failed" ? SeparateReplayMemory : PlatformAuditMemory,
            () => Execute([.. verify, "--deep-checks", digestFile, "--format", "json"]));
        if (expected == "failed")
        {
            if (result.Code == 0 || File.Exists(Path.Combine(output, "verified.json")))
                throw new InvalidOperationException("The changed platform definition was certified.");
            var failure = JsonSerializer.Deserialize<JsonElement>(result.Stdout).GetProperty("binding");
            var rejected = failure.GetProperty("facts").EnumerateArray()
                .Single(f => f.GetProperty("id").GetString() == "object-fields");
            if (rejected.GetProperty("status").GetString() != "failed" ||
                !rejected.GetProperty("reason").GetString()!.Contains("instance field 0x04000001", StringComparison.Ordinal))
                throw new InvalidOperationException("Expected the physical field diagnostic: " + result.Output);
            return;
        }
        if (result.Code != 0) throw new InvalidOperationException(result.Output);
        var binding = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "verified.json")))
            .GetProperty("binding");
        var facts = binding.GetProperty("facts").EnumerateArray().ToArray();
        var keyFact = facts.Single(f => f.GetProperty("id").GetString() == "public-key-tokens");
        if (keyFact.GetProperty("status").GetString() != "reconfirmed" ||
            keyFact.GetProperty("theorem").GetString() != "BindingAudit.publicKeyTokens")
            throw new InvalidOperationException("Signed and unsigned AssemblyRefs were not checked: " + keyFact);
        var fact = facts.Single(f => f.GetProperty("id").GetString() == "object-fields");
        if (fact.GetProperty("status").GetString() != expected ||
            fact.GetProperty("theorem").GetString() != (expected == "reconfirmed" ? "BindingAudit.objectFields" : null))
            throw new InvalidOperationException("Incorrect object-fields certificate: " + fact);
        if (File.Exists(previous))
        {
            var unused = binding.GetProperty("images").EnumerateArray()
                .Single(i => i.GetProperty("sha256").GetString() == Sha(previous));
            if (unused.GetProperty("role").GetString() != "unused")
                throw new InvalidOperationException("The facade selected the wrong version: " + unused);
        }
        foreach (var (file, assembly) in platforms)
        {
            var image = binding.GetProperty("images").EnumerateArray()
                .Single(i => i.GetProperty("identity").GetString() == assembly.FullName);
            if (image.GetProperty("role").GetString() != "platform" ||
                image.GetProperty("sha256").GetString() != Sha(file) ||
                image.GetProperty("status").GetString() != "reconfirmed")
                throw new InvalidOperationException("Incorrect platform image: " + image);
        }
    }

    WritePlatformImage(reference, runtime, FieldAttributes.Static, genericOwners: true);
    Check("reconfirmed", (reference, runtime));
    Console.WriteLine("PASS the exact platform reference permits a static field on System.Object");
    CheckGenericOwnerOrder(reference);
    WritePlatformImage(reference, runtime, default, core);
    var older = typeof(object).Assembly.GetName();
    older.Version = new Version(core.Version!.Major - 1, 0, 0, 0);
    WritePlatformImage(previous, older, FieldAttributes.Public);
    Check("not covered", (reference, runtime));
    Console.WriteLine("PASS a facade with only an older destination leaves System.Object fields uncovered");
    WritePlatformImage(definition, core, FieldAttributes.Static);
    Check("reconfirmed", (reference, runtime), (definition, core));
    Console.WriteLine("PASS the platform facade resolves System.Object in its exact destination");
    WritePlatformImage(definition, core, FieldAttributes.Public);
    Check("failed", (reference, runtime), (definition, core));
    Console.WriteLine("PASS a rehashed instance field in the forwarded definition fails the object-fields check");
    File.WriteAllText(digestFile, digests);
}

void CheckPlatformPair()
{
    var pairApp = fixture.Build("Pair", "DeepCli.Pair",
        "public static class Pair { public static int Quotient(int x, int y) => System.Math.DivRem(x, y).Quotient; }");
    var pairOutput = fixture.Artifact("PairExtraction");
    Run([.. cli, "extract", pairApp, "Pair::Quotient(int,int)", pairOutput]);
    var runtime = Assembly.Load("System.Runtime").GetName();
    var core = typeof(object).Assembly.GetName();
    var facade = Path.Combine(fixture.Root, "pair-facade.dll");
    var destination = Path.Combine(fixture.Root, "pair-definition.dll");
    var pairPins = Path.Combine(fixture.Root, "pair.sha256");
    var pairProof = At("Examples/Proofs/MathDivRemQuotient.lean");

    void Check(string expected, string[] images, bool wrongMathKind = false)
    {
        File.WriteAllLines(pairPins, images.Prepend(pairApp).Select(path => Sha(path) + "  " + path));
        var result = ReservingMemory(expected == "failed" ? SeparateReplayMemory : PlatformAuditMemory,
            () => Execute([.. cli, "verify", pairOutput, "--proof", pairProof, "--deep-checks", pairPins,
                "--format", "json"]));
        var certificate = Path.Combine(pairOutput, "verified.json");
        if (expected == "failed" ? result.Code == 0 || File.Exists(certificate) : result.Code != 0)
            throw new InvalidOperationException("Unexpected pair verification outcome: " + result.Output);
        var report = expected == "failed"
            ? JsonSerializer.Deserialize<JsonElement>(result.Stdout)
            : JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(certificate));
        var facts = report.GetProperty("binding").GetProperty("facts").EnumerateArray().ToArray();
        var kind = facts.Single(f => f.GetProperty("id").GetString() == "platform-type-kinds");
        if (wrongMathKind)
        {
            if (kind.GetProperty("status").GetString() != "failed")
                throw new InvalidOperationException("Expected the physical System.Math kind rejection: " + kind);
            return;
        }
        if (expected != "failed" && (kind.GetProperty("status").GetString() != expected ||
            kind.GetProperty("theorem").GetString() != (expected == "reconfirmed" ? "BindingAudit.platformKinds" : null)))
            throw new InvalidOperationException("Wrong platform kind coverage: " + kind);
        var pair = facts.Single(f => f.GetProperty("id").GetString() == "value-tuple-field-order");
        if (pair.GetProperty("status").GetString() != expected ||
            expected == "reconfirmed" && pair.GetProperty("theorem").GetString() != "BindingAudit.tupleFields")
            throw new InvalidOperationException("Incorrect tuple field-order report: " + pair);
        var count = facts.Count(fact => fact.GetProperty("status").GetString() == "reconfirmed");
        var publicKeys = facts.Single(f => f.GetProperty("id").GetString() == "public-key-tokens");
        if (expected != "failed" && (publicKeys.GetProperty("status").GetString() != "reconfirmed" ||
            publicKeys.GetProperty("theorem").GetString() != "BindingAudit.publicKeyTokens"))
            throw new InvalidOperationException("Missing publisher token proof for the pair assembly: " + publicKeys);
        if (expected == "reconfirmed" && count != 7 || expected == "not covered" && count != 5)
            throw new InvalidOperationException($"Unexpected number of reconfirmed facts: {count} ({expected}).");
        if (expected == "failed" &&
            !pair.GetProperty("reason").GetString()!.Contains("Item1, signature 061301", StringComparison.Ordinal))
            throw new InvalidOperationException("Missing physical tuple signature in the rejection: " + pair);
        if (expected == "not covered" && report.GetProperty("binding").GetProperty("images").EnumerateArray()
                .Single(image => image.GetProperty("sha256").GetString() == Sha(destination))
                .GetProperty("role").GetString() != "unused")
            throw new InvalidOperationException("The tuple forwarder selected a different assembly version.");
        if (expected != "failed" && facts.Single(f => f.GetProperty("id").GetString() == "object-fields")
                .GetProperty("status").GetString() != "reconfirmed")
            throw new InvalidOperationException("The supplied facade defines System.Object.");
    }

    WritePlatformImage(facade, runtime, FieldAttributes.Static, pairForward: core);
    var previousCore = typeof(object).Assembly.GetName();
    previousCore.Version = new Version(core.Version!.Major - 1, 0, 0, 0);
    WritePlatformImage(destination, previousCore, FieldAttributes.Static, definePair: true);
    Check("not covered", [facade, destination]);
    WritePlatformImage(destination, core, FieldAttributes.Static, definePair: true, definitionKeyFlag: false);
    Check("reconfirmed", [facade, destination]);
    WritePlatformImage(destination, core, FieldAttributes.Static, definePair: true, reverseSlots: true);
    Check("failed", [facade, destination]);
    WritePlatformImage(destination, core, FieldAttributes.Static, definePair: true);
    WritePlatformImage(facade, runtime, FieldAttributes.Static, pairForward: core, mathInterface: true);
    Check("failed", [facade, destination], wrongMathKind: true);
    Console.WriteLine("PASS a rehashed System.Math interface fails the platform kind check");
    Console.WriteLine("PASS tuple forwarding, missing destination and swapped physical generic field signatures");
}

void CheckGenericConstraints()
{
    var assembly = fixture.Build("Constraints", "DeepCli.Constraints", """
        namespace Gates;
        public interface IClosed<T> { }
        public class Box<T> { }
        public struct Both : IClosed<int>, IClosed<long>, IClosed<Box<int>> { public int Value; }
        public struct Pair<S, T> : IClosed<T> where S : unmanaged where T : unmanaged
        {
            public S First;
            public T Second;
        }
        public static class Counter
        {
            public static int Read<T>(int n) where T : struct, IClosed<int> => n + 1;
            public static int ReadWide<T>(int n) where T : struct, IClosed<long> => n + 1;
            public static int Identity<T, U>(int n) where T : struct, IClosed<U> where U : unmanaged => n;
            public static int Nested<T, U>(int n) where T : struct, IClosed<Box<U>> where U : unmanaged => n;
            public static int Entry(int n) =>
                ReadWide<Pair<int, long>>(Read<Both>(Identity<Both, int>(Nested<Both, int>(n))));
        }
        """);
    var extracted = fixture.Artifact("GenericExtraction");
    Run([.. cli, "extract", assembly, "Gates.Counter::Entry(System.Int32)", extracted]);
    var pins = Path.Combine(fixture.Root, "constraints.sha256");
    File.WriteAllText(pins, Sha(assembly) + "  " + assembly + Environment.NewLine);
    var proof = Path.Combine(fixture.Root, "Constraints.lean");
    File.WriteAllText(proof, """
        import Extracted
        open CIL
        set_option maxRecDepth 16384 in
        theorem twice (value : W32) (memory : Safety.Memory) :
            Safety.invoke Extracted.program 32 0 [.scalar (.i32 value)] memory =
              .ok (memory.enterActivation.enterActivation.enterActivation.enterActivation.enterActivation,
                [.scalar (.i32 ((value + 1) + 1))]) := rfl
        #print axioms twice
        """);
    Run([.. cli, "verify", extracted, "--proof", proof, "--theorem", "twice",
        "--deep-checks", pins, "--format", "json"]);
    using var report = JsonDocument.Parse(File.ReadAllText(Path.Combine(extracted, "verified.json")));
    var fact = report.RootElement.GetProperty("binding").GetProperty("facts").EnumerateArray()
        .Single(item => item.GetProperty("id").GetString() == "generic-constraints");
    if (fact.GetProperty("status").GetString() != "reconfirmed" ||
        fact.GetProperty("theorem").GetString() != "BindingAudit.genericConstraints")
        throw new InvalidOperationException("Incorrect generic constraint report: " + fact);
    var layout = report.RootElement.GetProperty("binding").GetProperty("facts").EnumerateArray()
        .Single(item => item.GetProperty("id").GetString() == "layout-content");
    if (layout.GetProperty("status").GetString() != "not covered")
        throw new InvalidOperationException("Generic layouts incorrectly reconfirmed: " + layout);
}

// A System.Runtime facade forwards System.Object and IBinaryInteger`1 to a CoreLib that defines both.
static void WriteForwardingImages(string facadePath, string corePath)
{
    var runtime = Assembly.Load("System.Runtime").GetName();
    var core = typeof(object).Assembly.GetName();
    (string Namespace, string Name)[] types = [("System", "Object"), ("System.Numerics", "IBinaryInteger`1")];
    WriteSystemImage(facadePath, runtime, rows =>
    {
        var target = rows.AddAssemblyReference(rows.GetOrAddString(core.Name!), core.Version!, default,
            rows.GetOrAddBlob(core.GetPublicKeyToken()!), default, default);
        const TypeAttributes forwarder = (TypeAttributes)0x00200000;
        foreach (var (space, name) in types)
        {
            rows.AddExportedType(forwarder, rows.GetOrAddString(space), rows.GetOrAddString(name), target, 0);
        }
    });
    WriteSystemImage(corePath, core, rows =>
    {
        var firstField = MetadataTokens.FieldDefinitionHandle(1);
        var firstMethod = MetadataTokens.MethodDefinitionHandle(1);
        rows.AddTypeDefinition(TypeAttributes.Public, rows.GetOrAddString(types[0].Namespace),
            rows.GetOrAddString(types[0].Name), default, firstField, firstMethod);
        var integer = rows.AddTypeDefinition(TypeAttributes.Public | TypeAttributes.Interface |
            TypeAttributes.Abstract, rows.GetOrAddString(types[1].Namespace), rows.GetOrAddString(types[1].Name),
            default, firstField, firstMethod);
        rows.AddGenericParameter(integer, default, rows.GetOrAddString("TSelf"), 0);
    });
}

// A signed image of the platform assembly `name` with a module type and the rows `content` adds.
static void WriteSystemImage(string path, AssemblyName name, Action<MetadataBuilder> content)
{
    var rows = new MetadataBuilder();
    rows.AddModule(0, rows.GetOrAddString(name.Name + ".dll"), rows.GetOrAddGuid(Guid.Empty), default, default);
    rows.AddAssembly(rows.GetOrAddString(name.Name!), name.Version!, default,
        rows.GetOrAddBlob(name.GetPublicKey()!), AssemblyFlags.PublicKey, AssemblyHashAlgorithm.Sha1);
    rows.AddTypeDefinition(default, default, rows.GetOrAddString("<Module>"), default,
        MetadataTokens.FieldDefinitionHandle(1), MetadataTokens.MethodDefinitionHandle(1));
    content(rows);
    var builder = new ManagedPEBuilder(PEHeaderBuilder.CreateLibraryHeader(),
        new MetadataRootBuilder(rows), new BlobBuilder());
    var bytes = new BlobBuilder();
    builder.Serialize(bytes);
    File.WriteAllBytes(path, bytes.ToArray());
}

// A constraint on a forwarded interface keeps the System.Runtime scope of its TypeRef.
// With the facade and the defining CoreLib supplied, the generic constraint check reconfirms it.
void CheckForwardedConstraint()
{
    var assembly = fixture.Build("ForwardedConstraint", "DeepCli.ForwardedConstraint", """
        namespace Forwarded;
        public static class Counter
        {
            public static int Read<T>(int n) where T : System.Numerics.IBinaryInteger<T> => n + 1;
            public static int Entry(int n) => Read<int>(n);
        }
        """);
    var extracted = fixture.Artifact("ForwardedConstraint");
    Run([.. cli, "extract", assembly, "Forwarded.Counter::Entry(System.Int32)", extracted]);
    var facade = Path.Combine(fixture.Root, "forwarding-facade.dll");
    var core = Path.Combine(fixture.Root, "forwarding-core.dll");
    WriteForwardingImages(facade, core);
    var pins = Path.Combine(fixture.Root, "forwarded.sha256");
    File.WriteAllLines(pins, new[] { assembly, facade, core }.Select(path => Sha(path) + "  " + path));
    var proof = Path.Combine(fixture.Root, "ForwardedConstraint.lean");
    File.WriteAllText(proof, """
        import Extracted
        open CIL
        set_option maxRecDepth 16384 in
        theorem once (value : W32) (memory : Safety.Memory) :
            Safety.invoke Extracted.program 32 0 [.scalar (.i32 value)] memory =
              .ok (memory.enterActivation.enterActivation, [.scalar (.i32 (value + 1))]) := rfl
        #print axioms once
        """);
    var result = ReservingMemory(PlatformAuditMemory, () => Execute([.. cli, "verify", extracted, "--proof", proof,
        "--theorem", "once", "--deep-checks", pins, "--format", "json"]));
    if (result.Code != 0)
    {
        throw new InvalidOperationException("The forwarded constraint was rejected: " + result.Output);
    }
    using var report = JsonDocument.Parse(File.ReadAllText(Path.Combine(extracted, "verified.json")));
    var fact = report.RootElement.GetProperty("binding").GetProperty("facts").EnumerateArray()
        .Single(item => item.GetProperty("id").GetString() == "generic-constraints");
    var reconfirmed = fact.GetProperty("status").GetString() == "reconfirmed" &&
        fact.GetProperty("theorem").GetString() == "BindingAudit.genericConstraints";
    if (!reconfirmed)
    {
        throw new InvalidOperationException("Incorrect forwarded constraint report: " + fact);
    }
    Console.WriteLine("PASS a constraint on a forwarded interface keeps its System.Runtime scope");
}

// Each assembly's checks, and the class tests beside its Total checks, verify separate extractions.
void CheckDispatchCatalogs() => Concurrently(() => CheckDispatchCatalog(changed: false),
    () => CheckDispatchCatalog(changed: true), CheckTwoAssemblyCatalogs);

void CheckDispatchCatalog(bool changed)
{
    var build = changed ? "FiveFaces" : "SixFaces";
    var assembly = fixture.Build(build, "DeepCli.Dispatch", $$"""
        namespace Geometry;
        public interface IShapeTag { int Tag(); int OtherTag(); }
        public interface IScale<T, U> { }
        public interface IColour { }
        public abstract class Shape { public abstract int Sides(); }
        public class Triangle : Shape, IShapeTag, IColour {
            public override int Sides() => 3;
            public int ReadScale(ref int scale) => scale;
            public T Load<T>(ref T value) => value;
            public static U Pick<T, U>(T first, U second)
                where T : class, IScale<U, T>, new() where U : struct => second;
            int IShapeTag.Tag() => 1;
            int IShapeTag.OtherTag() => 2;
        }
        public static class Polygons { public sealed class Equilateral : Triangle { } }
        public abstract class Solid { public abstract int Faces(); }
        public sealed class Cube : Solid, IColour { public override int Faces() => {{(changed ? 5 : 6)}}; }
        public sealed class TagOnly : IShapeTag { public int Tag() => 1; public int OtherTag() => 2; }
        public sealed class UnrelatedResource : System.IDisposable { void System.IDisposable.Dispose() { } }
        public static class Reader {
            public static int Total(Shape shape, Solid solid) => shape.Sides() + solid.Faces() + shape.Sides();
            public static Triangle Select(Shape shape, bool strict) =>
                strict ? ({{(changed ? "Polygons.Equilateral" : "Triangle")}})shape :
                    shape as {{(changed ? "Polygons.Equilateral" : "Triangle")}};
        }
        """);
    var pins = Path.Combine(fixture.Root, build + ".sha256");
    var output = fixture.Artifact(build + "Total");
    const string selector = "Geometry.Reader::Total(Geometry.Shape,Geometry.Solid)";
    var neighbour = changed ? null : fixture.Build("LocalParent", "DeepCli.Neighbour", """
        namespace Neighbours;
        public class LocalBase { }
        public sealed class LocalChild : LocalBase { }
        """);
    string[] images = neighbour is null ? [assembly] : [assembly, neighbour];
    File.WriteAllLines(pins, images.Select(path => Sha(path) + "  " + path));
    string[] references = neighbour is null ? [] : MultiAssemblyFixture.Reference(neighbour);
    Run([.. cli, "extract", assembly, selector, output, .. references]);
    var proof = Path.Combine(output, "Proof.lean");
    var template = File.ReadAllText(At("Tests/StrictBinding/DispatchTotal.lean.in"));
    var claim = changed ? "Refuted" : "Holds";
    var evidence = changed ? "refuted rfl" : "holds (by intro shape; cases shape <;> rfl)";
    File.WriteAllText(proof, template +
        $"\ntheorem correctness : contract.{claim} Extracted.program 0 := {evidence}\n" +
        "#print axioms correctness\nend DispatchGate\n");
    string[] binding = changed ? [] : ["--deep-checks", pins];
    Concurrently(() => CheckClassTests(assembly, build, changed), () =>
    {
        if (!changed)
        {
            var derived = "";
            Concurrently(() => derived = CheckForeignOverride(assembly, selector, changed: false),
                () => CheckForeignOverride(assembly, selector, changed: true));
            IncludeImageCases(proof, DispatchOverrideCases, ("DispatchImage", assembly),
                ("NeighbourImage", neighbour!), ("DerivedImage", derived));
        }
        Run([.. cli, "verify", output, "--proof", proof, "--theorem", "DispatchGate.correctness", .. binding]);
        using var report = JsonDocument.Parse(File.ReadAllText(Path.Combine(output, "verified.json")));
        if (changed)
        {
            var method = report.RootElement.GetProperty("refutation").GetProperty("method");
            if (method.GetProperty("assemblySha256").GetString() != Sha(assembly) ||
                !method.GetProperty("signature").GetString()!.Contains(selector, StringComparison.Ordinal))
                throw new InvalidOperationException("Wrong dispatch counterexample: " + method);
            return;
        }
        var fact = report.RootElement.GetProperty("binding").GetProperty("facts").EnumerateArray()
            .Single(item => item.GetProperty("id").GetString() == "dispatch-catalogs");
        if (fact.GetProperty("status").GetString() != "reconfirmed" ||
            fact.GetProperty("theorem").GetString() != "BindingAudit.dispatchCatalogs")
            throw new InvalidOperationException("Incorrect dispatch binding report: " + fact);
        RequireImageCaseAxioms(output, DispatchOverrideCases);
        Console.WriteLine("PASS physical dispatch binds nested owners, byrefs and other pinned images");
    });
}

string CheckForeignOverride(string assembly, string selector, bool changed)
{
    var build = changed ? "EightSides" : "SevenSides";
    var image = fixture.Build(build, "DeepCli.Neighbour", $$"""
        namespace Neighbours;
        public sealed class NewShape : Geometry.Shape { public override int Sides() => {{(changed ? 8 : 7)}}; }
        """, references: $"""<Reference Include="{System.Security.SecurityElement.Escape(assembly)}" />""");
    var context = new System.Runtime.Loader.AssemblyLoadContext(build, isCollectible: true);
    try
    {
        var home = context.LoadFromAssemblyPath(assembly);
        var foreign = context.LoadFromAssemblyPath(image);
        var total = home.GetType("Geometry.Reader", throwOnError: true)!.GetMethod("Total")!;
        var cube = Activator.CreateInstance(home.GetType("Geometry.Cube", throwOnError: true)!);
        var triangle = Activator.CreateInstance(home.GetType("Geometry.Triangle", throwOnError: true)!);
        var shape = Activator.CreateInstance(foreign.GetType("Neighbours.NewShape", throwOnError: true)!);
        if (!Equals(total.Invoke(null, [triangle, cube]), 12) ||
            !Equals(total.Invoke(null, [shape, cube]), changed ? 22 : 20))
            throw new InvalidOperationException("Unexpected CLR dispatch results for " + build);
    }
    finally { context.Unload(); }

    var output = fixture.Artifact(build + "Total");
    Run([.. cli, "extract", assembly, selector, output, .. MultiAssemblyFixture.Reference(image)]);
    var proof = Path.Combine(output, "Proof.lean");
    var template = File.ReadAllText(At("Tests/StrictBinding/ForeignOverride.lean.in"));
    var claim = changed ? "Refuted" : "Holds";
    var evidence = changed ? "refuted rfl" : "holds (by intro shape; cases shape <;> rfl)";
    File.WriteAllText(proof, template +
        $"\ntheorem correctness : contract.{claim} Extracted.program 0 := {evidence}\n" +
        "#print axioms correctness\nend ForeignOverride\n");
    var pins = Path.Combine(output, "inputs.sha256");
    File.WriteAllLines(pins, new[] { assembly, image }.Select(path => Sha(path) + "  " + path));
    string[] binding = changed ? [] : ["--deep-checks", pins];
    Run([.. cli, "verify", output, "--proof", proof, "--theorem", "ForeignOverride.correctness", .. binding]);
    using var report = JsonDocument.Parse(File.ReadAllText(Path.Combine(output, "verified.json")));
    if (changed)
    {
        var method = report.RootElement.GetProperty("refutation").GetProperty("method");
        if (method.GetProperty("assemblySha256").GetString() != Sha(assembly) ||
            method.GetProperty("signature").GetString() != "System.Int32 " + selector)
            throw new InvalidOperationException("Unexpected foreign override counterexample: " + method);
    }
    else
    {
        var fact = report.RootElement.GetProperty("binding").GetProperty("facts").EnumerateArray()
            .Single(item => item.GetProperty("id").GetString() == "dispatch-catalogs");
        if (fact.GetProperty("status").GetString() != "reconfirmed" ||
            fact.GetProperty("theorem").GetString() != "BindingAudit.dispatchCatalogs")
            throw new InvalidOperationException("Expected a physically bound foreign override: " + fact);
    }
    return image;
}

void CheckTwoAssemblyCatalogs()
{
    var library = fixture.Build("LocalClassLibrary", "Classes.Library", """
        namespace Far;
        public class Shape { }
        public class Second : Shape {
            public static T Keep<T, U>(T value) where T : IScale<T, U> => value;
            public static string Label(ref string text, object tag) => text;
        }
        public static class Family { public sealed class Child : Second { } }
        public static class Reader { public static int Test(Shape value) => value is Second ? 2 : 0; }
        public interface IScale<T, U> { }
        public class Box<T> { }
        """);
    var app = fixture.Build("LocalClassApp", "Classes.App", """
        namespace Near;
        public class Shape { }
        public sealed class First : Shape {
            public static U Pick<T, U>(T first, U second)
                where T : class, Far.IScale<Far.Box<Far.IScale<U, int>>, Far.IScale<T, string>>, new() => second;
            public static object Tag(string text) => text;
        }
        public static class Reader {
            public static int Both(Shape local, Far.Shape other) => Far.Reader.Test(other) +
                (local is First ? 4 : 0) + (other is Far.Second ? 8 : 0) + (other is Far.Family.Child ? 16 : 0);
        }
        """, references: $"<Reference Include=\"Classes.Library\"><HintPath>{library}</HintPath></Reference>");
    const string selector = "Near.Reader::Both(Near.Shape,Far.Shape)";
    var changedLibrary = fixture.Artifact("ChangedClassLibrary");
    Directory.CreateDirectory(changedLibrary);
    var changed = Path.Combine(changedLibrary, Path.GetFileName(library));
    RetargetForeignClassTest(library, changed);
    var template = File.ReadAllText(At("Tests/StrictBinding/TwoClassTests.lean.in"));
    foreach (var image in new[] { library, changed })
    {
        var original = image == library;
        var output = fixture.Artifact(original ? "TwoAssemblyCatalogs" : "ChangedTwoAssemblyCatalogs");
        Run([.. cli, "extract", app, selector, output, .. MultiAssemblyFixture.Reference(image)]);
        var proof = Path.Combine(output, "Proof.lean");
        var claim = original ? "Holds" : "Refuted";
        var evidence = original
            ? "holds (by rintro ⟨localMatch, other⟩; cases localMatch <;> cases other <;> rfl)"
            : "refuted rfl";
        File.WriteAllText(proof, template +
            $"\ntheorem correctness : contract.{claim} Extracted.program 0 := {evidence}\n" +
            "#print axioms correctness\nend BothCatalogs\n");
        var pins = Path.Combine(output, "inputs.sha256");
        File.WriteAllLines(pins, new[] { app, image }.Select(path => Sha(path) + "  " + path));
        string[] binding = original ? ["--deep-checks", pins] : [];
        if (original)
            IncludeImageCases(proof, TwoCatalogCases, ("AppImage", app), ("LibImage", library));
        Run([.. cli, "verify", output, "--proof", proof, "--theorem", "BothCatalogs.correctness", .. binding]);
        using var receipt = JsonDocument.Parse(File.ReadAllText(Path.Combine(output, "verified.json")));
        if (!original)
        {
            var method = receipt.RootElement.GetProperty("refutation").GetProperty("method");
            if (method.GetProperty("assemblySha256").GetString() != Sha(app) ||
                method.GetProperty("signature").GetString() != "System.Int32 " + selector)
                throw new InvalidOperationException("Unexpected two-assembly refutation: " + method);
            continue;
        }
        var fact = receipt.RootElement.GetProperty("binding").GetProperty("facts").EnumerateArray()
            .Single(item => item.GetProperty("id").GetString() == "dispatch-catalogs");
        if (fact.GetProperty("status").GetString() != "reconfirmed" ||
            fact.GetProperty("theorem").GetString() != "BindingAudit.dispatchCatalogs")
            throw new InvalidOperationException("Expected both methods' physical class catalogs: " + fact);
        RequireImageCaseAxioms(output, TwoCatalogCases);
    }
    Console.WriteLine("PASS changing the foreign class token refutes the unchanged caller's return contract");
}

// The fixture's tiny method begins with ldarg.0 and isinst Far.Second. Change just its TypeDef token.
static void RetargetForeignClassTest(string source, string destination)
{
    var bytes = File.ReadAllBytes(source);
    using var pe = new PEReader(new MemoryStream(bytes));
    var metadata = pe.GetMetadataReader();
    TypeDefinitionHandle FarType(string name) => metadata.TypeDefinitions.Single(handle =>
    {
        var type = metadata.GetTypeDefinition(handle);
        return metadata.StringComparer.Equals(type.Namespace, "Far") && metadata.StringComparer.Equals(type.Name, name);
    });
    var reader = metadata.GetTypeDefinition(FarType("Reader"));
    var method = reader.GetMethods().Select(metadata.GetMethodDefinition)
        .Single(definition => metadata.StringComparer.Equals(definition.Name, "Test"));
    var body = pe.GetMethodBody(method.RelativeVirtualAddress);
    if (!pe.PEHeaders.TryGetDirectoryOffset(new DirectoryEntry(method.RelativeVirtualAddress, body.Size), out var start)
        || (bytes[start] & 3) != 2 || bytes[start + 1] != 0x02 || bytes[start + 2] != 0x75)
        throw new InvalidDataException("Expected the tiny Far.Reader.Test body to start with ldarg.0; isinst.");
    var operand = bytes.AsSpan(start + 3, sizeof(int));
    if (BinaryPrimitives.ReadInt32LittleEndian(operand) != MetadataTokens.GetToken(FarType("Second")))
        throw new InvalidDataException("Expected isinst Far.Second.");
    BinaryPrimitives.WriteInt32LittleEndian(operand, MetadataTokens.GetToken(FarType("Shape")));
    File.WriteAllBytes(destination, bytes);
}

void CheckClassTests(string assembly, string build, bool changed)
{
    const string selector = "Geometry.Reader::Select(Geometry.Shape,System.Boolean)";
    var output = fixture.Artifact(build + "Select");
    Run([.. cli, "extract", assembly, selector, output]);
    var proof = Path.Combine(output, "Proof.lean");
    var template = File.ReadAllText(At("Tests/StrictBinding/ClassTest.lean.in"));
    var claim = changed ? "Refuted" : "Holds";
    var evidence = changed ? "refuted rfl" :
        "holds (by rintro ⟨present, strict⟩; cases present <;> cases strict <;> rfl)";
    var strictCast = changed
        ? "\ntheorem strictCast : contract.Refuted Extracted.program 0 := refutedCast rfl\n#print axioms strictCast\n"
        : "";
    File.WriteAllText(proof, template + strictCast +
        $"\ntheorem correctness : contract.{claim} Extracted.program 0 := {evidence}\n" +
        "#print axioms correctness\nend ClassTest\n");
    var pins = Path.Combine(output, "inputs.sha256");
    File.WriteAllText(pins, Sha(assembly) + "  " + assembly + "\n");
    string[] binding = changed ? [] : ["--deep-checks", pins];
    if (!changed)
        IncludeImageCases(proof, ClassTestCases, ("TypeTestImage", assembly));
    Run([.. cli, "verify", output, "--proof", proof, "--theorem", "ClassTest.correctness", .. binding]);
    using var report = JsonDocument.Parse(File.ReadAllText(Path.Combine(output, "verified.json")));
    if (changed)
    {
        var method = report.RootElement.GetProperty("refutation").GetProperty("method");
        if (method.GetProperty("assemblySha256").GetString() != Sha(assembly) ||
            !method.GetProperty("signature").GetString()!.Contains(selector, StringComparison.Ordinal))
            throw new InvalidOperationException("Unexpected class-test counterexample: " + method);
        return;
    }
    var fact = report.RootElement.GetProperty("binding").GetProperty("facts").EnumerateArray()
        .Single(item => item.GetProperty("id").GetString() == "dispatch-catalogs");
    if (fact.GetProperty("status").GetString() != "reconfirmed" ||
        fact.GetProperty("theorem").GetString() != "BindingAudit.dispatchCatalogs")
        throw new InvalidOperationException("Incorrect class-test binding: " + fact);
    RequireImageCaseAxioms(output, ClassTestCases);
}

void CheckLayoutContent()
{
    var assemblies = new List<string>();
    foreach (bool changed in new[] { false, true })
    {
        var build = changed ? "RelocatedFields" : "OriginalFields";
        var assembly = fixture.Build(build, "DeepCli.Layouts", $$"""
            using System.Runtime.InteropServices;
            namespace Gates;
            [StructLayout(LayoutKind.Explicit, Pack = 2, Size = 24)]
            public struct Overlay {
                [FieldOffset(0)] public uint Tag;
                [FieldOffset({{(changed ? 4 : 8)}})] public int Value;
                [FieldOffset(16)] public long Stamp;
                public static int Outside;
            }
            public static class Cells {
                public readonly struct Left { public readonly int Code; }
                public struct Right { public int Code; }
            }
            public enum Tone : ushort { Low, High }
            [StructLayout(LayoutKind.Sequential, Pack = {{(changed ? 8 : 1)}})]
            public readonly struct Packed {
                public readonly short Flag;
                public readonly uint Count;
                public readonly Cells.Left First;
                public readonly Cells.Right Second;
                public readonly Tone Mode;
            }
            [System.Runtime.CompilerServices.InlineArray(513)]
            public struct Buffer { private int first; }
            [System.Runtime.CompilerServices.InlineArray(2)]
            public struct Pair { private int first; }
            [System.Obsolete]
            public struct Other { public int Value; }
            public static class Reader {
                public static int Read(ref Overlay row) => row.Value;
                public static uint ReadPacked(ref Packed row) => row.Count;
            }
            public interface IMarker { }
            public struct Tagged : IMarker { public int Value; }
            public struct Envelope { public Tagged Item; }
            [System.Obsolete]
            public struct Legacy : IMarker { public int Value; }
            """);
        assemblies.Add(assembly);
        var pins = Path.Combine(fixture.Root, build + ".sha256");
        File.WriteAllText(pins, Sha(assembly) + "  " + assembly + Environment.NewLine);
        foreach (var (method, type, offset) in new[] { ("Read", "Overlay", "8"), ("ReadPacked", "Packed", "2") })
        {
            var output = fixture.Artifact(build + method);
            Run([.. cli, "extract", assembly, $"Gates.Reader::{method}(Gates.{type}&)", output]);
            var proof = Path.Combine(output, "Proof.lean");
            var (claim, lemma, evidence) = changed
                ? ("Refuted", "refuted", "readAtOffset (Extracted.fieldRef0_shape rfl) witness")
                : ("Holds", "holds", "readAtOffset (Extracted.fieldRef0_shape rfl)");
            var template = File.ReadAllText(At("Tests/StrictBinding/LayoutRead.lean.in"));
            File.WriteAllText(proof, template.Replace("FIELD_OFFSET", offset, StringComparison.Ordinal)
                .Replace("READ_OFFSET", changed ? "4" : offset, StringComparison.Ordinal) +
                $"\ntheorem correctness : contract.{claim} Extracted.program 0 := {lemma} ({evidence})\n" +
                "#print axioms correctness\nend LayoutGate\n");
            string[] binding = changed ? [] : ["--deep-checks", pins];
            var cases = method == "Read" ? ImportedLayoutCases : AggregateLayoutCases;
            if (!changed)
            {
                // The consumer comparison below needs only the method contract, without image-specific checks.
                var controls = Path.Combine(output, "LayoutChecks.lean");
                File.Copy(proof, controls);
                IncludeImageCases(controls, cases, ("LayoutImage", assembly));
                proof = controls;
            }
            Run([.. cli, "verify", output, "--proof", proof, "--theorem", "LayoutGate.correctness", .. binding]);
            using var report = JsonDocument.Parse(File.ReadAllText(Path.Combine(output, "verified.json")));
            if (changed)
            {
                var counter = report.RootElement.GetProperty("refutation").GetProperty("method");
                var signature = counter.GetProperty("signature").GetString()!;
                if (counter.GetProperty("assemblySha256").GetString() != Sha(assembly) ||
                    !signature.Contains("::" + method + "(", StringComparison.Ordinal))
                    throw new InvalidOperationException("Wrong layout counterexample: " + counter);
                continue;
            }
            var fact = report.RootElement.GetProperty("binding").GetProperty("facts").EnumerateArray()
                .Single(item => item.GetProperty("id").GetString() == "layout-content");
            if (fact.GetProperty("status").GetString() != "reconfirmed" ||
                fact.GetProperty("theorem").GetString() != "BindingAudit.layoutContent")
                throw new InvalidOperationException("Incorrect layout binding report: " + fact);
            RequireImageCaseAxioms(output, cases);
            Console.WriteLine($"PASS {type} and its selected layout rows bind and forged rows are refused");
        }
    }
    // Both assemblies contain the same ReadPacked instructions. The changed packing moves Count.
    var manifest = Path.Combine(fixture.Root, "layout-gates.json");
    var results = Path.Combine(fixture.Root, "layout-results.json");
    var proofRoot = ConsumerPackage("LayoutConsumer");
    File.Copy(Path.Combine(fixture.Artifact("OriginalFieldsReadPacked"), "Proof.lean"),
        Path.Combine(proofRoot, "Proof.lean"));
    File.Copy(Path.Combine(fixture.Artifact("RelocatedFieldsReadPacked"), "Proof.lean"),
        Path.Combine(proofRoot, "Moved.lean"));
    File.WriteAllText(manifest, JsonSerializer.Serialize(new
    {
        schema = 1, proofRoot, outputRoot = "layout-gates",
        gates = new[] { new
        {
            name = "packed", method = "Gates.Reader::ReadPacked(Gates.Packed&)", profiles = new[] { "scalar" },
            assembly = assemblies[0], proof = "Proof.lean", theorem = "LayoutGate.correctness",
            variants = new object[]
            {
                new { name = "identical", assembly = assemblies[0], expect = "unchanged", program = "same" },
                new { name = "moved", assembly = assemblies[1], expect = "unchanged", program = "different" },
                new { name = "wrong-pack", assembly = assemblies[1], expect = "rejected", program = "different",
                    refutation = new { proof = "Moved.lean", theorem = "LayoutGate.correctness" } },
                new { name = "claimed-same", assembly = assemblies[1], expect = "unchanged", program = "same" }
            }
        } }
    }));
    var compared = Execute([.. cli, "gates", manifest, "--results", results]);
    if (compared.Code != 1) throw new InvalidOperationException(compared.Output);
    using var receipt = JsonDocument.Parse(File.ReadAllText(results));
    var rows = receipt.RootElement.GetProperty("rows").EnumerateArray().ToDictionary(row =>
        row.GetProperty("variant").GetString()!);
    var wrongPack = rows["wrong-pack"];
    if (rows.Count != 5 || rows["production"].GetProperty("status").GetString() != "verified" ||
        wrongPack.GetProperty("status").GetString() != "rejected" ||
        wrongPack.GetProperty("program").GetString() != "passed" ||
        wrongPack.GetProperty("statement").GetProperty("status").GetString() != "same" ||
        wrongPack.GetProperty("refutation").GetProperty("status").GetString() != "verified" ||
        File.Exists(Path.Combine(wrongPack.GetProperty("output").GetString()!, "verified.json")) ||
        rows["identical"].GetProperty("status").GetString() != "unchanged" ||
        rows["moved"].GetProperty("status").GetString() != "unchanged" ||
        rows["claimed-same"].GetProperty("status").GetString() != "failed" ||
        rows["claimed-same"].GetProperty("stage").GetString() != "program comparison" ||
        !rows["claimed-same"].GetProperty("error").GetString()!.Contains("but it is different.", StringComparison.Ordinal))
        throw new InvalidOperationException(compared.Output);
    Console.WriteLine("PASS unchanged ReadPacked IL with a relocated field compares as a different program");
}

// The published Windows runtime pack is independent of the runtime executing the tests.
void CheckPinnedCoreLib(string runtime, bool verify)
{
    var examples = At("Examples/Assembly/bin/Examples.dll");
    var facade = Path.Combine(runtime, "System.Runtime.dll");
    var core = Path.Combine(runtime, "System.Private.CoreLib.dll");
    const string facadeDigest = "fa44e6e28f385224ff981086d9ca7aad2c9f49ee4de0152913eff60cb4e25416";
    const string coreDigest = "7b82f62a60e1673863813dd78af931a775be0630570a377cffa9e8cb9cb7abab";
    if (Sha(facade) != facadeDigest || Sha(core) != coreDigest)
    {
        throw new InvalidOperationException("Expected Microsoft.NETCore.App.Runtime.win-x64 11.0.0.");
    }

    var output = fixture.Artifact("PercentCoreLib");
    Run([.. cli, "extract", examples, "Examples.Throws::Percent(System.UInt32)", output]);
    var files = new[] { examples, facade, core };
    CheckDeclarationChanges(output, files);
    if (!verify)
    {
        return;
    }

    var pins = Path.Combine(fixture.Root, "percent-corelib.sha256");
    File.WriteAllLines(pins, files.Select(path => Sha(path) + "  " + path));
    Run([.. cli, "verify", output, "--proof", At("Examples/Proofs/Percent.lean"), "--theorem",
        "ExampleProof.correctness", "--deep-checks", pins]);
    using var report = JsonDocument.Parse(File.ReadAllText(Path.Combine(output, "verified.json")));
    var binding = report.RootElement.GetProperty("binding");
    var facts = binding.GetProperty("facts").EnumerateArray().ToArray();
    foreach (var id in new[] { "body-bytes", "metadata-rows" })
    {
        var fact = facts.Single(item => item.GetProperty("id").GetString() == id);
        if (fact.GetProperty("status").GetString() != "reconfirmed")
        {
            throw new InvalidOperationException($"The audit did not bind the managed declaration in {fact}.");
        }
    }
    var images = binding.GetProperty("images").EnumerateArray().ToArray();
    if (images.Length != files.Length || images.Any(image => image.GetProperty("status").GetString() != "reconfirmed"))
    {
        throw new InvalidOperationException("The joint audit did not reconfirm all three image digests.");
    }
    Console.WriteLine("PASS the full Windows CoreLib, facade and managed declarations pass joint verification");
}

// Changing only declaration evidence isolates the two checks from the file's digest and the extraction integrity check.
void CheckDeclarationChanges(string output, string[] paths)
{
    var path = Path.Combine(output, "DeclarationClaims.lean");
    using (var file = File.CreateText(path))
    {
        file.WriteLine("import StrictBinding.Evidence");
        file.WriteLine(File.ReadAllText(Path.Combine(output, "Extracted.lean")));
        List<string> pins = [];
        for (var index = 0; index < paths.Length; index++)
        {
            var identity = System.Reflection.AssemblyName.GetAssemblyName(paths[index]).FullName;
            file.WriteLine($"namespace Pin{index}");
            file.WriteLine(BindingImage.Definitions(File.ReadAllBytes(paths[index])));
            file.WriteLine($"end Pin{index}");
            pins.Add($"⟨{LeanString(identity)}, Pin{index}.image⟩");
        }
        file.WriteLine($$"""
            namespace DeclarationClaims
            open StrictBinding CIL.Extraction

            /-- The selected assembly, facade and defining CoreLib. -/
            def images : List PinnedImage := [{{string.Join(",\n  ", pins)}}]

            /-- The extracted methods followed by the getter declaration. -/
            def evidence (change : MethodEvidence → MethodEvidence) :=
              Extracted.methodEvidence ++ Extracted.managedDeclarations.map change

            /-- Only the first byte of the declaration body changes. -/
            def changedBody (item : MethodEvidence) : MethodEvidence :=
              { item with body.bytes := item.body.bytes.modify 0 (· ^^^ 1) }

            /-- Byte four of MethodDef follows the four zeroed RVA bytes. -/
            def changedRow (item : MethodEvidence) : MethodEvidence :=
              let rows := item.body.metadata.own.rows.map fun (token, bytes) =>
                (token, if token == item.original.token then bytes.modify 4 (· ^^^ 1) else bytes)
              { item with body.metadata.own.rows := rows }

            /-- Both claims hold for the real extraction, including the declaration. -/
            theorem accepted : Extracted.managedDeclarations.length = 1 ∧
                BodiesBound images (evidence id) ∧ MetadataRowsBound images (evidence id) := by
              exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
            #print axioms accepted

            /-- A changed declaration body is rejected despite unchanged executable methods. -/
            theorem body_rejected : ¬ BodiesBound images (evidence changedBody) := by decide +kernel
            #print axioms body_rejected

            /-- The declaration's own MethodDef row must agree independently of its body. -/
            theorem row_rejected : ¬ MetadataRowsBound images (evidence changedRow) := by decide +kernel
            #print axioms row_rejected
            end DeclarationClaims
            """);
    }
    CheckLean(["lake", "build", "CIL", "StrictBinding.Evidence"]);
    CheckLean(["lake", "env", "lean", path]);
    Console.WriteLine("PASS real managed declaration body and MethodDef mutations are rejected by the kernel");

    static void CheckLean(string[] command)
    {
        if (Run(command).Contains("sorryAx", StringComparison.Ordinal))
        {
            throw new InvalidDataException($"The declaration checks depend on sorryAx in {string.Join(' ', command)}.");
        }
    }
}

// The packaged constructor rows of Throws.Percent are System.Private.CoreLib rows behind System.Runtime forwarders.
// A digest file that pins only Examples.dll leaves every whole-evidence fact not covered, with the names it lacks.
void CheckPackageEvidence()
{
    var examples = At("Examples/Assembly/bin/Examples.dll");
    var output = fixture.Artifact("Percent");
    Run([.. cli, "extract", examples, "Examples.Throws::Percent(System.UInt32)", output]);
    var pins = Path.Combine(fixture.Root, "percent.sha256");
    File.WriteAllText(pins, Sha(examples) + "  " + examples + Environment.NewLine);
    Run([.. cli, "verify", output, "--proof", At("Examples/Proofs/Percent.lean"), "--theorem",
        "ExampleProof.correctness", "--deep-checks", pins]);
    using var report = JsonDocument.Parse(File.ReadAllText(Path.Combine(output, "verified.json")));
    var facts = report.RootElement.GetProperty("binding").GetProperty("facts").EnumerateArray()
        .ToDictionary(fact => fact.GetProperty("id").GetString()!);
    foreach (var id in new[] { "body-bytes", "metadata-rows", "static-data" })
    {
        var fact = facts[id];
        var reason = fact.GetProperty("reason").GetString() ?? "";
        if (fact.GetProperty("status").GetString() != "not covered" ||
            !reason.Contains("System.Private.CoreLib, Version=11.0.0.0", StringComparison.Ordinal) ||
            !reason.Contains("System.Runtime, Version=11.0.0.0", StringComparison.Ordinal) ||
            reason.Contains("Examples, Version", StringComparison.Ordinal) ||
            reason.Contains("managed declarations", StringComparison.Ordinal))
            throw new InvalidOperationException("Packaged evidence coverage is misreported: " + fact);
    }
    Console.WriteLine("PASS packaged CoreLib rows are not covered when the CoreLib and facade images are missing");
}

// A literal ArgumentException construction binds its CoreLib constructor and carries System.Runtime and CoreLib rows.
// Neither assembly is an identity.json pin, so a run without the CoreLib image cannot cover the checks that read them.
// Each such check is reported not covered and the deep run succeeds, with or without the System.Runtime facade.
void CheckArgumentPackage()
{
    var assembly = fixture.Build("ArgumentPackage", "DeepCli.ArgumentPackage", """
        namespace PackageFixture;
        public interface IWidth { }
        public struct Narrow : IWidth { public int Value; }
        public static class Lengths
        {
            public static int Require<T>(int length) where T : struct, IWidth
            {
                if (length < 0) Fail(nameof(length));
                return length;
            }
            static void Fail(string name) => throw new System.ArgumentException("The length is negative.", name);
            public static int Entry(int length) => Require<Narrow>(length);
        }
        """);
    var extracted = fixture.Artifact("ArgumentPackage");
    Run([.. cli, "extract", assembly, "PackageFixture.Lengths::Entry(System.Int32)", extracted]);
    var bound = File.ReadAllText(Path.Combine(extracted, "Extracted.lean"))
        .Contains("Runtime.Net11WinX64.packagePins", StringComparison.Ordinal);
    if (!bound)
    {
        throw new InvalidOperationException("The ArgumentException construction did not bind its CoreLib constructor.");
    }
    var proof = Path.Combine(fixture.Root, "ArgumentPackage.lean");
    File.WriteAllText(proof, """
        import Extracted
        open CIL
        set_option maxRecDepth 16384 in
        theorem accepted (memory : Safety.Memory) :
            Safety.invoke Extracted.program 32 0 [.scalar (.i32 5)] memory =
              .ok (memory.enterActivation.enterActivation, [.scalar (.i32 5)]) := rfl
        #print axioms accepted
        """);
    // The running runtime's System.Runtime is a facade that forwards System.Object to CoreLib.
    var facade = Path.Combine(Path.GetDirectoryName(typeof(object).Assembly.Location)!, "System.Runtime.dll");
    var binding = VerifyArgumentPackage(extracted, proof, "argument.sha256", [assembly]);
    RequireCoreLibUncovered(binding, ["generic-constraints", "body-bytes", "metadata-rows"]);
    binding = VerifyArgumentPackage(extracted, proof, "argument-facade.sha256", [assembly, facade]);
    RequireCoreLibUncovered(binding,
        ["generic-constraints", "object-fields", "public-key-tokens", "body-bytes", "metadata-rows"]);
    var image = binding.GetProperty("images").EnumerateArray()
        .Single(item => item.GetProperty("sha256").GetString() == Sha(facade));
    var reconfirmedPlatform = image.GetProperty("role").GetString() == "platform" &&
        image.GetProperty("status").GetString() == "reconfirmed";
    if (!reconfirmedPlatform)
    {
        throw new InvalidOperationException("The supplied facade was not pinned: " + image);
    }
    Console.WriteLine("PASS a bound ArgumentException constructor leaves CoreLib checks not covered without images");
}

// Deep-checks the package extraction against the listed images and returns the binding section of its report.
JsonElement VerifyArgumentPackage(string extracted, string proof, string digestName, string[] images)
{
    var pins = Path.Combine(fixture.Root, digestName);
    File.WriteAllLines(pins, images.Select(path => Sha(path) + "  " + path));
    var result = ReservingMemory(PlatformAuditMemory, () => Execute([.. cli, "verify", extracted, "--proof", proof,
        "--theorem", "accepted", "--deep-checks", pins, "--format", "json"]));
    if (result.Code != 0)
    {
        throw new InvalidOperationException("The package deep check failed: " + result.Output);
    }
    using var report = JsonDocument.Parse(File.ReadAllText(Path.Combine(extracted, "verified.json")));
    return report.RootElement.GetProperty("binding").Clone();
}

// Each listed fact is not covered, and its reason names the CoreLib whose image the digest file lacks.
static void RequireCoreLibUncovered(JsonElement binding, string[] ids)
{
    var facts = binding.GetProperty("facts").EnumerateArray().ToDictionary(fact => fact.GetProperty("id").GetString()!);
    foreach (var id in ids)
    {
        var reason = facts[id].GetProperty("reason").GetString() ?? "";
        var uncovered = facts[id].GetProperty("status").GetString() == "not covered" &&
            reason.Contains("System.Private.CoreLib, Version=11.0.0.0", StringComparison.Ordinal);
        if (!uncovered)
        {
            throw new InvalidOperationException("Package coverage is misreported: " + facts[id]);
        }
    }
}

void CheckEnumStorage()
{
    var assembly = fixture.Build("Enums", "DeepCli.Enums", """
        namespace EnumFixture;
        public enum Flags : ulong { One = 1 }
        public static class Operations
        {
            public static Flags Set(Flags input) => input | Flags.One;
        }
        """);
    var extracted = fixture.Artifact("EnumExtraction");
    Run([.. cli, "extract", assembly, "EnumFixture.Operations::Set(EnumFixture.Flags)", extracted]);
    var pins = Path.Combine(fixture.Root, "enum.sha256");
    File.WriteAllText(pins, Sha(assembly) + "  " + assembly + Environment.NewLine);
    var verified = Execute([.. cli, "verify", extracted, "--proof", At("Examples/Proofs/EnumFlags.lean"),
        "--theorem", "ExampleProof.correctness", "--deep-checks", pins, "--format", "json"]);
    if (verified.Code != 0) throw new InvalidOperationException(verified.Output);
    using var report = JsonDocument.Parse(File.ReadAllText(Path.Combine(extracted, "verified.json")));
    var fact = report.RootElement.GetProperty("binding").GetProperty("facts").EnumerateArray()
        .Single(item => item.GetProperty("id").GetString() == "enum-underlying-types");
    if (fact.GetProperty("status").GetString() != "reconfirmed" ||
        fact.GetProperty("theorem").GetString() != "BindingAudit.enumStorage")
        throw new InvalidOperationException("Incorrect enum storage report: " + fact);
}

void CheckPublisherKey()
{
    var identity = JsonSerializer.SerializeToElement(new
    {
        assemblySha256 = Sha(app),
        assemblyIdentity = AssemblyName.GetAssemblyName(app).FullName
    });
    // The platform checks rewrite the shared digest file meanwhile, so this check reads its own copy.
    var keyDigests = Path.Combine(fixture.Root, "keys.sha256");
    File.WriteAllText(keyDigests, digests);
    var inputs = DeepCheckInputs.Read(keyDigests);
    var planned = inputs.MatchPins(identity);
    if (planned.Count != 2 || !planned[0].KeyCheck || !planned[1].Reference ||
        planned[1].Platform || planned[1].Identity != AssemblyName.GetAssemblyName(lib).FullName)
        throw new InvalidOperationException("The digest-listed library did not match the unpinned AssemblyRef.");

    var unusedReference = fixture.Build("ReferenceProbe", libName,
        "namespace MultiFixture; public static class Mix { public static ulong Step(ulong x) => x * 3 + 1; " +
        "public static void Print() => System.Console.WriteLine(); }");
    var bytes = File.ReadAllBytes(unusedReference);
    using (var pe = new PEReader(new MemoryStream(bytes, writable: false)))
    {
        var metadata = pe.GetMetadataReader();
        var handle = metadata.AssemblyReferences.Single(h =>
            metadata.StringComparer.Equals(metadata.GetAssemblyReference(h).Name, "System.Console"));
        var signature = metadata.GetMethodDefinition(metadata.MethodDefinitions.First()).Signature;
        var width = metadata.GetBlobReader(signature).Length;
        if (width is 0 or 8 || metadata.GetHeapSize(HeapIndex.Blob) >= 65536)
            throw new InvalidOperationException("Expected a short non-token signature and two-byte blob indices.");
        // AssemblyRef.PublicKeyOrToken follows the four version components and the flags.
        var row = metadata.GetTableMetadataOffset(TableIndex.AssemblyRef) +
            (MetadataTokens.GetRowNumber(handle) - 1) * metadata.GetTableRowSize(TableIndex.AssemblyRef);
        System.Buffers.Binary.BinaryPrimitives.WriteUInt16LittleEndian(
            bytes.AsSpan(pe.PEHeaders.MetadataStartOffset + row + 12),
            checked((ushort)MetadataTokens.GetHeapOffset(signature)));
    }
    var changed = Path.Combine(fixture.Root, "short-token.dll");
    File.WriteAllBytes(changed, bytes);
    var extraction = fixture.Artifact("ShortToken");
    Run([.. cli, "extract", app, "MultiFixture.Application::Direct(System.UInt64)", extraction,
        "--reference", changed]);
    var digestPath = Path.Combine(fixture.Root, "short-token.sha256");
    File.WriteAllText(digestPath, $"{Sha(app)}  {Path.GetRelativePath(fixture.Root, app)}\n" +
        $"{Sha(changed)}  {Path.GetFileName(changed)}\n");
    var result = ReservingMemory(SeparateReplayMemory, () => Execute([.. cli, "verify", extraction, "--proof", proof,
        "--theorem", "MultiAssemblyProof.correctness", "--deep-checks", digestPath, "--format", "json"]));
    if (result.Code == 0 || File.Exists(Path.Combine(extraction, "verified.json")))
        throw new InvalidOperationException("A malformed token in a supplied assembly was certified.");
    var failure = JsonSerializer.Deserialize<JsonElement>(result.Stdout).GetProperty("binding");
    var rejected = failure.GetProperty("facts").EnumerateArray()
        .Single(fact => fact.GetProperty("id").GetString() == "public-key-tokens");
    if (rejected.GetProperty("status").GetString() != "failed" ||
        !rejected.GetProperty("reason").GetString()!.Contains("AssemblyRef System.Console", StringComparison.Ordinal))
        throw new InvalidOperationException("Missing publisher-key rejection: " + result.Output);
    Console.WriteLine("PASS an invalid AssemblyRef token outside the method slice fails with partial reference inputs");
}

if (args is ["--keys"])
{
    CheckPublisherKey();
    return;
}

if (args is ["--pair"])
{
    CheckPlatformPair();
    return;
}

if (args is ["--platform"])
{
    CheckPlatformObject();
    return;
}

void Refused(string name, string[] command, string? expectedStage = null)
{
    var result = Execute(command);
    if (result.Code == 0) throw new InvalidOperationException(name + " was accepted");
    if (expectedStage is not null)
    {
        var report = JsonSerializer.Deserialize<JsonElement>(result.Stdout);
        if (report.GetProperty("stage").GetString() != expectedStage ||
            report.GetProperty("binding").ValueKind != JsonValueKind.Null)
            throw new InvalidOperationException(name + " has the wrong failure boundary: " + result.Output);
    }
    Console.WriteLine("PASS " + name);
}

// The deep checks run only as an option of verify, so a command name that is not one of the listed commands
// is a usage error that runs nothing, whatever it is called.
void RefusedAsUnknownCommand(string[] cli, string output, string digestFile)
{
    foreach (var name in new[] { "audit" + "-binding", "audit", "binding-audit", "strict-binding", "deep-checks",
                 "deep", "verify-deep", "audit-deep" })
    {
        var result = Execute([.. cli, name, output, "--deep-checks", digestFile]);
        if (result.Code == 0 || !result.Output.Contains("Stage: arguments", StringComparison.Ordinal) ||
            !result.Output.Contains("Usage: leancil", StringComparison.Ordinal) ||
            result.Output.Contains("Binding:", StringComparison.Ordinal) ||
            result.Output.Contains("BindingAudit", StringComparison.Ordinal) ||
            result.Output.Contains("StrictBinding", StringComparison.Ordinal))
            throw new InvalidOperationException(name + " was not refused as an unknown command: " + result.Output);
    }
    Console.WriteLine("PASS unknown audit command names");
}

// The help text lists the deep checks only as an option of verify. The one audit command, audit-library, checks
// the theorems of a Lean library and runs no binding check.
void RequireNoSeparateAudit(string[] cli)
{
    var help = Execute([.. cli, "--help"]);
    // A command's usage wraps onto indented lines that do not start with `leancil`; each belongs to the command above.
    var commands = help.Stdout.ReplaceLineEndings("\n").Split('\n')
        .Aggregate(new List<string>(), (joined, raw) =>
        {
            var line = raw.Trim().StartsWith("Usage: ", StringComparison.Ordinal) ? raw.Trim()["Usage: ".Length..]
                : raw.Trim();
            if (line.StartsWith("leancil ", StringComparison.Ordinal)) joined.Add(line);
            else if (line.Length > 0 && raw.StartsWith(' ') && joined.Count > 0) joined[^1] = $"{joined[^1]} {line}";
            return joined;
        }).ToArray();
    var names = commands.Select(line => line.Split(' ')[1])
        .Where(name => !name.StartsWith("--", StringComparison.Ordinal)).ToArray();
    var audits = names.Where(name => name.Contains("audit", StringComparison.OrdinalIgnoreCase)).ToArray();
    var deepLines = commands.Where(line => line.Contains("--deep-checks", StringComparison.Ordinal)).ToArray();
    if (help.Code != 0 || !names.Contains("verify") || !audits.SequenceEqual(["audit-library"]) ||
        deepLines.Length != 1 || !deepLines[0].StartsWith("leancil verify ", StringComparison.Ordinal) ||
        help.Stdout.Contains("binding audit", StringComparison.OrdinalIgnoreCase))
        throw new InvalidOperationException("The help text names a separate audit entry: " + help.Output);
    Console.WriteLine("PASS help names no separate audit command");
}

if (args is not (["--consumer"] or ["--mutations"] or ["--controls"] or ["--final-mutations"]))
{
    Refused("missing digest option value", [.. verify, "--format", "json", "--deep-checks"], "arguments");
    Refused("duplicate digest option", [.. verify, "--format", "json", "--deep-checks", digestFile,
        "--deep-checks", digestFile], "arguments");
    Refused("missing digest file", [.. verify, "--deep-checks", digestFile + ".missing", "--format", "json"],
        "arguments");
    foreach (var content in new[] { "malformed\n", new string('0', 64) + "  " + app + "\n",
        Sha(app) + "  " + app + "\n" })
    {
        File.WriteAllText(digestFile, content);
        Refused("invalid or missing image digest", [.. verify, "--deep-checks", digestFile, "--format", "json"],
            "arguments");
    }
    File.WriteAllBytes(digestFile, [0xff]);
    Refused("invalid UTF-8 digest file", [.. verify, "--deep-checks", digestFile, "--format", "json"], "arguments");
    File.WriteAllText(digestFile, digests);
    foreach (var command in new[] { "verify-batch", "gates", "watch", "workspace", "check", "audit-library" })
        Refused(command + " rejects deep option", [.. cli, command, output, "--deep-checks", digestFile]);
    RefusedAsUnknownCommand(cli, output, digestFile);
    RequireNoSeparateAudit(cli);
    Refused("invalid proof root", [.. verify, "--proof-root", fixture.Root + ".missing", "--deep-checks",
        digestFile, "--format", "json"], "extraction integrity");
    File.Delete(Path.Combine(output, "verification.json"));
    if (args is ["--arguments"]) return;

    // The binding text, platform image and consumer checks share the digest file and the Direct extraction.
    ReservingMemory(VerifyMemory, () => Concurrently(() =>
        {
            CheckBindingText();
            CheckPlatformObject();
            if (args is not ["--text"]) CheckConsumerRoot();
        },
        CheckPackageEvidence, CheckArgumentPackage, CheckPlatformPair, CheckDispatchCatalogs, CheckPublisherKey,
        CheckLayoutContent, CheckGenericConstraints, CheckForwardedConstraint, CheckEnumStorage, CheckStaticTable));
}

void CheckBindingText()
{
    var ordinary = Execute(verify);
    if (ordinary.Code != 0 || !ordinary.Stdout.Contains("Binding: default", StringComparison.Ordinal) ||
        ordinary.Stdout.Split(": trusted", StringSplitOptions.None).Length != 15 ||
        ordinary.Output.Contains("BindingAudit", StringComparison.Ordinal))
        throw new InvalidOperationException("Default binding output or work changed: " + ordinary.Output);
    var deep = ReservingMemory(PlatformAuditMemory, () => Execute([.. verify, "--deep-checks", digestFile]));
    string[] reconfirmed = ["body-bytes", "metadata-rows", "member-links", "static-data"];
    if (deep.Code != 0 || !deep.Stdout.Contains("StrictBinding sources:", StringComparison.Ordinal) ||
        deep.Stdout.Split(": not covered", StringSplitOptions.None).Length != 11)
        throw new InvalidOperationException("Deep binding text is incomplete: " + deep.Output);
    string[] factNames =
    [
        "body-bytes", "metadata-rows", "member-links", "platform-type-kinds", "enum-underlying-types",
        "value-tuple-field-order", "object-fields", "layout-content", "dispatch-catalogs", "static-data",
        "generic-constraints", "public-key-tokens", "import-identities", "imported-layouts"
    ];
    foreach (var fact in factNames)
        if (!ordinary.Stdout.Contains(fact + ": trusted", StringComparison.Ordinal) ||
            !deep.Stdout.Contains(fact + (reconfirmed.Contains(fact) ? ": reconfirmed" : ": not covered"),
                StringComparison.Ordinal))
            throw new InvalidOperationException("Binding text omitted wire name " + fact);
    Console.WriteLine("PASS default and deep binding text");
}

void CheckStaticTable()
{
    var tables = fixture.Build("Table", "DeepCli.Table", """
        public static class Table {
            static System.ReadOnlySpan<uint> Words => [11, 13, 17, 19, 23, 29, 31, 37];
            public static uint Third() => Words[2];
        }
        """);
    var tableOutput = fixture.Artifact("Third");
    Run([.. cli, "extract", tables, "Table::Third()", tableOutput]);
    var tableDigest = Path.Combine(fixture.Root, "table.sha256");
    File.WriteAllText(tableDigest, Sha(tables) + "  " + Path.GetRelativePath(fixture.Root, tables) + "\n");
    var tableProof = Path.Combine(fixture.Root, "Third.lean");
    File.WriteAllText(tableProof, """
        import Extracted
        import CIL.Safety.Execution

        open CIL CIL.Safety
        namespace ExampleProof

        example : Extracted.methodEvidence.any (fun item => item.closed.staticFields.any
            (fun site => site.2.rvaSize == some 32)) = true := by decide +kernel

        theorem correctness : (invoke Extracted.program 64 0 [] Memory.empty).map Prod.snd =
            .ok [.scalar (.i32 17)] := by rfl
        #print axioms correctness
        end ExampleProof

        """);
    IncludeImageCases(tableProof, StaticSiteCases, ("RvaImage", tables));
    Run([.. cli, "verify", tableOutput, "--proof", tableProof, "--deep-checks", tableDigest]);
    var binding = JsonSerializer.Deserialize<JsonElement>(
        File.ReadAllText(Path.Combine(tableOutput, "verified.json"))).GetProperty("binding");
    var data = binding.GetProperty("facts").EnumerateArray().Single(fact =>
        fact.GetProperty("id").GetString() == "static-data");
    if (data.GetProperty("status").GetString() != "reconfirmed" ||
        data.GetProperty("theorem").GetString() != "BindingAudit.staticData")
        throw new InvalidOperationException("The compiled table has no audited physical-data theorem.");
    Console.WriteLine("PASS the third word comes from a 32-byte RVA field in the pinned table assembly");

    RequireImageCaseAxioms(tableOutput, StaticSiteCases);
    Console.WriteLine("PASS the pinned FieldRVA rejects a matching prefix, changed bytes and a missing RVA marker");
}

// The CLI kernel-replays every declaration in the proof module, including the physical mutation controls.
static void IncludeImageCases(string proof, string cases, params (string Module, string Assembly)[] images)
{
    var imports = new SortedSet<string>(StringComparer.Ordinal)
        { "StrictBinding.Image", "CIL.Extraction.FixedDigits", "Lean.Util.CollectAxioms" };
    string Body(string path)
    {
        var lines = File.ReadAllLines(path);
        var count = 0;
        while (count < lines.Length && lines[count].StartsWith("import ", StringComparison.Ordinal))
            imports.Add(lines[count++]["import ".Length..]);
        return string.Join('\n', lines.Skip(count));
    }
    var original = Body(proof);
    var controls = Body(At(cases));
    var mutations = imports.Remove("Tests.StrictBinding.Mutation") ? Body(At("Tests/StrictBinding/Mutation.lean")) : "";
    var definitions = new List<string>();
    foreach (var (module, assembly) in images)
    {
        if (!imports.Remove(module)) throw new InvalidDataException(cases + " does not import " + module);
        var bytes = BindingImage.Definitions(File.ReadAllBytes(assembly));
        definitions.Add($"namespace {module}\n{bytes}\nend {module}");
    }
    // A theorem under test may refer to an extraction declaration outside the translation certificate.
    const string extractionAxioms = """
        run_cmd do
          let env ← Lean.getEnv
          let some index := env.getModuleIdx? `Extracted | throwError "missing Extracted"
          for decl in env.header.moduleData[index.toNat]!.constNames do
            if (← Lean.collectAxioms decl).contains ``sorryAx then
              throwError "extracted declaration {decl} depends on sorryAx"
        """;
    File.WriteAllText(proof, string.Join('\n', imports.Select(module => "import " + module)) + "\n\n" +
        original + "\n" + extractionAxioms + "\n" + mutations + "\n" + string.Join('\n', definitions) +
        "\n" + controls + "\n");
}

static void RequireImageCaseAxioms(string output, string cases)
{
    const string print = "#print axioms ";
    var messages = File.ReadAllText(Path.Combine(output, "proof-messages.txt"));
    var module = Path.GetFileNameWithoutExtension(cases);
    var theorems = File.ReadLines(At(cases))
        .Where(line => line.StartsWith(print, StringComparison.Ordinal))
        .Select(line => module + "." + line[print.Length..].Trim()).ToArray();
    if (theorems.Length == 0 || messages.Contains("sorryAx", StringComparison.Ordinal))
        throw new InvalidDataException("Missing or incomplete proof of physical cases: " + cases);
    foreach (var theorem in theorems)
        if (!messages.Contains("'" + theorem + "'", StringComparison.Ordinal))
            throw new InvalidDataException("Expected an axiom report for " + theorem);
}
if (args is ["--text"]) return;
if (args is ["--mutations"])
    CheckDeepBinding(fixture.Root, cli, output, app, lib, libName, verify);
if (args is ["--controls"])
    CheckDeepBinding(fixture.Root, cli, output, app, lib, libName, verify, controlsOnly: true);
if (args is ["--final-mutations"])
    CheckDeepBinding(fixture.Root, cli, output, app, lib, libName, verify, finalOnly: true);
if (args is ["--consumer"]) CheckConsumerRoot();

string ConsumerPackage(string directory)
{
    var package = Path.Combine(fixture.Root, directory);
    Directory.CreateDirectory(package);
    var revision = Run(["git", "rev-parse", "HEAD"], Root).Trim();
    File.WriteAllText(Path.Combine(package, "lakefile.toml"), $"""
        name = "deep_cli_consumer"
        [[require]]
        name = "leancil"
        git = {JsonSerializer.Serialize(Root.Replace('\\', '/'))}
        rev = "{revision}"
        """);
    File.Copy(At("lean-toolchain"), Path.Combine(package, "lean-toolchain"));
    Run(["lake", "update"], package);
    return package;
}

void CheckConsumerRoot()
{
    var package = ConsumerPackage("Consumer");
    var consumerProof = Path.Combine(package, "Proof.lean");
    File.Copy(proof, consumerProof);
    string[] consumer = [.. cli, "verify", output, "--proof", consumerProof, "--theorem",
        "MultiAssemblyProof.correctness", "--proof-root", package, "--deep-checks", digestFile, "--format", "json"];
    var checkedConsumer = Execute(consumer);
    if (checkedConsumer.Code != 0) throw new InvalidOperationException(checkedConsumer.Output);
    var consumerReport = JsonSerializer.Deserialize<JsonElement>(checkedConsumer.Stdout);
    var binding = consumerReport.GetProperty("binding");
    if (binding.GetProperty("mode").GetString() != "deep" ||
        binding.GetProperty("facts").GetArrayLength() != 14 ||
        binding.GetProperty("facts")[0].GetProperty("status").GetString() != "reconfirmed")
        throw new InvalidOperationException("Consumer CLI did not retain deep binding");
    Console.WriteLine("PASS proof-root CLI deep verification");
    File.WriteAllText(consumerProof,
        "import Extracted\nnamespace MultiAssemblyProof\ntheorem correctness : False := by exact True.intro\n" +
        "end MultiAssemblyProof\n");
    var rejected = Execute(consumer);
    if (rejected.Code == 0 || File.Exists(Path.Combine(output, "verified.json")))
        throw new InvalidOperationException("Rejected consumer proof published a certificate");
    var failed = JsonSerializer.Deserialize<JsonElement>(rejected.Stdout);
    var failedFile = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "failed.json")));
    var failureBinding = failed.GetProperty("binding");
    if (!JsonElement.DeepEquals(failureBinding, failedFile.GetProperty("binding")) ||
        failureBinding.GetProperty("facts").GetArrayLength() != 14 ||
        failureBinding.GetProperty("facts").EnumerateArray().Any(fact =>
            fact.GetProperty("status").GetString() != "not covered"))
        throw new InvalidOperationException("Failed consumer binding payload is inconsistent: " + rejected.Output);
    Console.WriteLine("PASS failed.json and JSON retain the same incomplete deep attempt");
}
