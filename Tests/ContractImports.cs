#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ../scripts/Consumer/ConsumerVerification.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include PreparedLeanFixtures.cs
#:include GeneratedEvidence.cs
#:include DeepImportChecks.cs
#:include ContractSidecars.cs
#:include ModuleBuilds.cs
#:include ImportUseFixtures.cs

using System.Text.Json;
using System.Text.Json.Nodes;
using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;

string fixture = At("Tests/ContractImports");
string directory = At("artifacts/ContractImports");
Directory.CreateDirectory(directory);
Run(["dotnet", "build", Path.Combine(fixture, "App/App.csproj"), "-c", "Release"]);
string originalApp = Path.Combine(fixture, "App/bin/ImportFixture.App.dll");
string originalLibrary = Path.Combine(fixture, "Lib/bin/ImportFixture.Lib.dll");
string app = Path.Combine(directory, "ImportFixture.App.dll");
string library = Path.Combine(directory, "ImportFixture.Lib.dll");
string sidecar = Path.Combine(directory, "ImportFixture.Lib.leancil.contracts");
string output = Path.Combine(directory, "extraction");
const string interfaceModule = "PublishedImportContract";
string expectedHash = "";
string expectedInterfaceHash = "";
JsonObject contract = null!;
string[] cli = ["dotnet", ExtractorPath];
string[] Command(string method = "Entry", bool includeImport = true, params string[] extra) =>
    [.. cli, "extract", app, "ImportFixture.Application::" + method + "(ulong)", output,
        .. includeImport ? new[] { "--import", sidecar, "--import-sha256", "ImportFixture.Lib=" + expectedHash, "--import-interface-sha256", "ImportFixture.Lib=" + expectedInterfaceHash } : [], .. extra];

void Reject(string[] command, string diagnostic)
{
    (int Code, string Output, string Stdout, string Stderr) result = Execute(command);
    if (result.Code != 1 || !result.Output.Contains(diagnostic, StringComparison.Ordinal))
        throw new InvalidOperationException("Expected " + diagnostic + ": " + result.Output);
}

void Save(bool bind = true, bool updatePin = true)
{
    if (bind) BindContractInterface(contract);
    if (updatePin) expectedInterfaceHash = contract["interfaceDigest"]!.GetValue<string>();
    File.WriteAllText(sidecar, contract.ToJsonString());
}

using Program interfaceVerification = new();
string interfaceLibrary = interfaceVerification.Library(Inputs(At("CIL.lean")));
string headerMarker = Path.Combine(directory, "header-command-executed");
File.Delete(headerMarker);
var headerSources = new SortedDictionary<string, string>(StringComparer.Ordinal)
{
    ["Comments"] = "/- outer /- nested -/ -/ import Alpha\n-- comment\nimport Beta.Gamma\n",
    ["Module"] = "module\npublic import Alpha\npublic meta import Beta.Gamma\nimport all Private\n",
    ["Prelude"] = "prelude\nimport Alpha\n",
    ["Source"] = "import Lean\nrun_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile " +
        JsonSerializer.Serialize(headerMarker) + " \"executed\"\n"
};
var parsedHeaders = interfaceVerification.ContractModuleImports(directory, headerSources);
if (!parsedHeaders["Comments"].SequenceEqual(["Alpha", "Beta.Gamma"]) ||
    !parsedHeaders["Module"].SequenceEqual(["Alpha", "Beta.Gamma", "Private"]) ||
    !parsedHeaders["Prelude"].SequenceEqual(["Alpha"]) ||
    !parsedHeaders["Source"].SequenceEqual(["Lean"]) || File.Exists(headerMarker))
    throw new InvalidOperationException("Contract header parsing changed imports or executed source commands.");
Exception? malformedHeader = null;
try { interfaceVerification.ContractModuleImports(directory, new() { ["Invalid"] = "import\n" }); }
catch (InvalidOperationException error) { malformedHeader = error; }
if (malformedHeader is null || !malformedHeader.Message.Contains("Invalid contract interface import header"))
    throw new InvalidOperationException("Malformed contract header was not rejected by Lean's parser.");
Run([interfaceVerification.LeanExecutable, At("Tests/ContractClosure.lean")],
    leanPath: interfaceVerification.SessionLeanPath(interfaceLibrary),
    streamOutput: true, progress: "Canonical contract closure tests");
string interfaceSource = File.ReadAllText(Path.Combine(fixture, "ImportFixture.lean"));
string closureDigest = interfaceVerification.ContractClosureDigest(Path.Combine(directory, "interface-probe"),
    interfaceModule, interfaceSource, "ImportFixture.addOne");

void Reset()
{
    Directory.CreateDirectory(output);
    File.Delete(Path.Combine(output, "verification.json"));
    File.Copy(originalApp, app, true);
    File.Copy(originalLibrary, library, true);
    expectedHash = Sha(library);
    contract = ImportFixtureContract(library, interfaceModule, interfaceSource, closureDigest);
    contract["fullVerificationLocator"] = Path.Combine(directory, "deleted-library-proofs");
    Save();
}

void MutateLibrary(Action<ModuleDefinition> mutation)
{
    using ModuleDefinition module = ModuleDefinition.ReadModule(new MemoryStream(File.ReadAllBytes(library)));
    mutation(module);
    module.Write(library);
    expectedHash = Sha(library);
    contract["implementationSha256"] = expectedHash;
    contract["certifications"]![0]!["implementationSha256"] = expectedHash;
    Save();
}

void CheckInterfaceReuse()
{
    Reset();
    contract["exports"]![0]!["profiles"]!.AsArray().Add("x64-v3");
    JsonObject certification = contract["certifications"]![0]!.DeepClone().AsObject();
    certification["profile"] = "x64-v3";
    contract["certifications"]!.AsArray().Add(certification);
    Save();
    string reuseRoot = Path.Combine(directory, "interface-reuse-" + Guid.NewGuid().ToString("N"));
    string reusePackage = Path.Combine(reuseRoot, "Package");
    Directory.CreateDirectory(reusePackage);
    File.Copy(At("lean-toolchain"), Path.Combine(reusePackage, "lean-toolchain"));
    string revision = Run(["git", "rev-parse", "HEAD"], Root).Trim();
    File.WriteAllText(Path.Combine(reusePackage, "lakefile.toml"),
        "name = \"interface_reuse\"\n[[require]]\nname = \"leancil\"\ngit = " +
        JsonSerializer.Serialize(Root.Replace('\\', '/')) + "\nrev = " + JsonSerializer.Serialize(revision) + "\n");
    Run(["lake", "update"], reusePackage);
    string proof = Path.Combine(reusePackage, "Proof.lean");
    File.Copy(Path.Combine(fixture, "Caller.lean"), proof);
    var requests = new[] { "scalar", "x64-v3" }.Select(profile =>
    {
        string extraction = Path.Combine(reuseRoot, profile);
        string[] command = Command(extra: [profile]);
        command[5] = extraction;
        Run(command);
        return new { output = extraction, proof, theorem = "ExampleProof.correctness" };
    }).ToArray();
    string manifest = Path.Combine(reuseRoot, "batch.json");
    File.WriteAllText(manifest, JsonSerializer.Serialize(new { schema = 1, proofRoot = reusePackage, requests }));
    string trace = Path.Combine(reuseRoot, "trace");
    string? priorTrace = Environment.GetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY");
    try
    {
        Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", trace);
        Run([.. cli, "verify-batch", manifest, "--fresh"]);
    }
    finally { Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", priorTrace); }
    JsonElement[] records = Directory.EnumerateFiles(trace, "*.jsonl").SelectMany(File.ReadLines)
        .Select(line => JsonSerializer.Deserialize<JsonElement>(line)).ToArray();
    string Transcript(JsonElement record) => File.ReadAllText(Path.Combine(trace,
        record.GetProperty("transcript").GetString()!));
    JsonElement[] builds = records.Where(record => record.GetProperty("stage").GetString() ==
        "Compiling published contract interfaces").ToArray();
    int compiled = builds.Sum(record => BuiltModules(Transcript(record)).Count(name => name == interfaceModule));
    int replayed = records.Where(record => record.GetProperty("exitCode").GetInt32() == 0 &&
            record.GetProperty("stage").GetString()!.Contains("kernel replay", StringComparison.OrdinalIgnoreCase))
        .SelectMany(record => Transcript(record).Split('\n').Where(line => line.StartsWith('{')))
        .Select(line => JsonSerializer.Deserialize<JsonElement>(line))
        .Count(record => record.TryGetProperty("module", out JsonElement module) && module.GetString() == interfaceModule);
    if (builds.Length != 2 || compiled != 1 || replayed < 2)
        throw new InvalidOperationException($"Interface reuse mismatch: {builds.Length} checks, {compiled} builds, {replayed} replays.");
    Console.WriteLine("PASS identical published interfaces compile once across fresh extraction groups and replay independently");
    var selected = requests[0];
    var pinManifest = Path.Combine(reuseRoot, "images.sha256");
    File.WriteAllText(pinManifest, Sha(app) + "  " + Path.GetRelativePath(reuseRoot, app) + "\n");
    var deepInputs = DeepCheckInputs.Read(pinManifest);
    var extractionIdentity = ExtractionIdentity.Read(selected.output);
    if (deepInputs.MatchPins(extractionIdentity.Root).Count != 1 || extractionIdentity.Imports.Length == 0)
        throw new InvalidOperationException(
            "Imported-interface deep fixture lost its executable pin or typed import.");
    using Program deepConsumer = new();
    var deepReport = deepConsumer.VerifyConsumer(app, proof, selected.output, "ExampleProof.correctness",
        reusePackage, null, null, deepInputs);
    if (deepReport.binding.mode != BindingMode.Deep ||
        deepReport.binding.facts.Single(fact => fact.id == BindingFact.BodyBytes).status != BindingStatus.Reconfirmed)
        throw new InvalidOperationException("Consumer deep verification did not check the imported caller body.");
    Console.WriteLine("PASS consumer deep audit checks the caller with an independently audited published interface");
    RequireDeepImports(deepConsumer.deepImports, "published-interface consumer");
    var reuseHits = deepConsumer.deepCacheHits;
    deepConsumer.VerifyConsumer(app, proof, selected.output, "ExampleProof.correctness", reusePackage, null, null,
        deepInputs);
    if (deepConsumer.deepCacheHits != reuseHits + 1)
        throw new InvalidOperationException("An unchanged published-interface deep request did not reuse its result.");
    Console.WriteLine("PASS an unchanged published-interface deep request reuses its result");
    // Neither module is in the deep import closure, so a restored result meets the change only in later guards.
    foreach (var changedModule in new[] { "ExtractedImports", interfaceModule })
    {
        var changeToken = Guid.NewGuid().ToString("N");
        File.AppendAllText(proof, "\n-- " + changeToken + "\n");
        var beforeChange = Receipts();
        var publications = deepConsumer.publishedSuccess.Count;
        var hits = deepConsumer.deepCacheHits;
        bool changed = false;
        string? diagnostic = null;
        try
        {
            deepConsumer.VerifyConsumer(app, proof, selected.output, "ExampleProof.correctness", reusePackage, null,
                stage =>
                {
                    // The key is read after this stage, so the change meets the restore decision.
                    if (stage != "deep-check sources" || changed) return;
                    var session = Directory.EnumerateDirectories(Path.GetTempPath(), "leancil-consumer-*")
                        .Single(candidate => File.Exists(Path.Combine(candidate, "LeanCILProof.lean")) &&
                            File.ReadAllText(Path.Combine(candidate, "LeanCILProof.lean"))
                                .Contains(changeToken, StringComparison.Ordinal));
                    SameLengthChange(Path.Combine(session, ".lake/packages/leancil_generated/.lake/build/lib/lean",
                        changedModule + ".olean"));
                    changed = true;
                }, deepInputs);
        }
        catch (Exception error) when (error is InvalidOperationException or InvalidDataException &&
            error.Message.Contains("changed", StringComparison.Ordinal)) { diagnostic = error.Message; }
        var afterChange = Receipts();
        if (!changed || diagnostic is null || deepConsumer.deepCacheHits != hits + 1 ||
            File.Exists(Path.Combine(selected.output, "verified.json")) ||
            deepConsumer.publishedSuccess.Count != publications || !Same(beforeChange, afterChange))
            throw new InvalidOperationException("A same-length change to " + changedModule +
                " beside a restored deep result was not rejected without receipts: " + diagnostic + "; restored " +
                (deepConsumer.deepCacheHits - hits) + ", report " +
                File.Exists(Path.Combine(selected.output, "verified.json")) + ", published " +
                string.Join(", ", deepConsumer.publishedSuccess.Skip(publications)) + ", changed " +
                string.Join(", ", beforeChange.Keys.Union(afterChange.Keys).Where(path =>
                    beforeChange.GetValueOrDefault(path) != afterChange.GetValueOrDefault(path))));
        Console.WriteLine("PASS a same-length " + changedModule + " change beside a restored deep result is " +
            "rejected without receipts: " + diagnostic.Split('\n')[0]);
    }
    var token = Guid.NewGuid().ToString("N");
    File.AppendAllText(proof, "\n-- " + token + "\n");
    // Other sessions on the machine share the success cache, so only this driver's own entries are compared.
    SortedDictionary<string, string> Receipts() => HashFiles(deepConsumer.publishedSuccess
        .Distinct(StringComparer.Ordinal).SelectMany(key => new[] { "receipt.json", "receipt.hmac" }
            .Select(name => Path.Combine(SuccessCacheRoot, key, name)))
        .Where(File.Exists).Select(path => (path, path)));
    var receipts = Receipts();
    var publishedBefore = deepConsumer.publishedSuccess.Count;
    bool mutated = false;
    bool rejected = false;
    try
    {
        deepConsumer.VerifyConsumer(app, proof, selected.output, "ExampleProof.correctness", reusePackage, null,
            stage =>
            {
                if (stage != "deep checks" || mutated) return;
                var session = Directory.EnumerateDirectories(Path.GetTempPath(), "leancil-consumer-*")
                    .Single(candidate => File.Exists(Path.Combine(candidate, "LeanCILProof.lean")) &&
                        File.ReadAllText(Path.Combine(candidate, "LeanCILProof.lean"))
                            .Contains(token, StringComparison.Ordinal));
                var artifact = Path.Combine(session, ".lake/packages/leancil_generated/.lake/build/lib/lean",
                    interfaceModule + ".olean");
                if (!File.Exists(artifact))
                    throw new InvalidOperationException("Accepted interface artifact is missing.");
                File.WriteAllBytes(artifact + ".unexpected", [0]);
                mutated = true;
            }, deepInputs);
    }
    catch (InvalidOperationException error) when (error.Message.Contains("Compiled artifacts changed",
        StringComparison.Ordinal)) { rejected = true; }
    if (!mutated || !rejected || File.Exists(Path.Combine(selected.output, "verified.json")) ||
        deepConsumer.publishedSuccess.Count != publishedBefore || !Same(receipts, Receipts()))
        throw new InvalidOperationException(
            "Changed published interface escaped deep inventory or published a receipt.");
    Console.WriteLine("PASS consumer deep audit rejects a new published-interface companion without receipts");
    Reset();
}

void CheckImportUses()
{
    Reset();
    File.Delete(sidecar);
    var manifest = Path.Combine(directory, "import-uses.json");
    string[] extract = Command("Entry", false, "--external-effects", manifest);
    static MethodDefinition Method(ModuleDefinition module, string name) =>
        module.GetType("ImportFixture.Application").Methods.Single(method => method.Name == name);

    void Calls(bool first, bool deadTail, bool other)
    {
        using var module = ModuleDefinition.ReadModule(originalApp);
        var body = Method(module, "Entry").Body;
        var add = (MethodReference)body.Instructions.Single(site => site.OpCode == OpCodes.Call).Operand;
        var twice = Method(module, "Mixed").Body.Instructions.Select(site => site.Operand)
            .OfType<MethodReference>().Single(target => target.Name == "Twice");
        var assembly = ((AssemblyNameReference)add.DeclaringType.Scope).FullName;
        File.WriteAllText(manifest, JsonSerializer.Serialize(new
        {
            schema = 1, opaqueTypes = Array.Empty<string>(),
            calls = new[] { new { assembly, signature = add.FullName } }
        }));
        body.Instructions.Clear();
        var il = body.GetILProcessor();
        il.Emit(OpCodes.Ldarg_0);
        if (first) il.Emit(OpCodes.Call, add);
        if (deadTail)
        {
            il.Emit(OpCodes.Ret);
            il.Emit(OpCodes.Ldarg_0);
        }
        il.Emit(OpCodes.Call, other ? twice : add);
        il.Emit(OpCodes.Ret);
        module.Write(app);
    }

    string Accept(int[] positions, int callee = 1, string[]? command = null)
    {
        Run(command ?? extract);
        Run([.. cli, "check", output]);
        var source = Path.Combine(output, "Extracted.lean");
        var text = File.ReadAllText(source);
        var links = DirectLinks(text, callee);
        if (links.Any(link => link.Method != 0) || !links.Select(link => link.Pc).Order().SequenceEqual(positions))
            throw new InvalidOperationException("The imported call positions differ from the reached uses.");
        Run([interfaceVerification.LeanExecutable, source],
            leanPath: interfaceVerification.SessionLeanPath(interfaceLibrary),
            streamOutput: true, progress: "Checking links for imported calls");
        return text;
    }

    // Loading a method address exercises the member signature without needing call arguments.
    void DeadMember(Action<MethodReference>? edit = null)
    {
        using var module = ModuleDefinition.ReadModule(originalApp);
        var body = Method(module, "Entry").Body;
        var add = (MethodReference)body.Instructions.Single(site => site.OpCode == OpCodes.Call).Operand;
        edit?.Invoke(add);
        body.Instructions.Clear();
        var il = body.GetILProcessor();
        il.Emit(OpCodes.Ldarg_0);
        il.Emit(OpCodes.Ret);
        il.Emit(OpCodes.Ldftn, add);
        il.Emit(OpCodes.Pop);
        il.Emit(OpCodes.Ldarg_0);
        il.Emit(OpCodes.Ret);
        module.Write(app);
    }

    void CheckMemberReferences()
    {
        DeadMember();
        Accept([], command: Command("Entry", false));
        DeadMember(member =>
            ((AssemblyNameReference)member.DeclaringType.Scope).Version = new Version(9, 0, 0, 0));
        Reject(Command("Entry", false, "--reference", library), "Pinned assembly does not match its reference");

        const string unsupported = "Unsupported unreachable external member";
        DeadMember(member => member.HasThis = true);
        Reject(Command("Entry", false), unsupported);
        DeadMember(member => member.CallingConvention = MethodCallingConvention.VarArg);
        Reject(Command("Entry", false), unsupported);
        DeadMember(member =>
        {
            var owner = new GenericInstanceType(member.DeclaringType);
            owner.GenericArguments.Add(member.Module.TypeSystem.UInt64);
            member.DeclaringType = owner;
        });
        Reject(Command("Entry", false), unsupported);

        const string unresolved = "Unresolved type in unreachable external signature";
        DeadMember(member => member.Parameters[0].ParameterType = new ArrayType(member.DeclaringType));
        Reject(Command("Entry", false), unresolved);
        DeadMember(member => member.ReturnType = new ByReferenceType(member.DeclaringType));
        Reject(Command("Entry", false), unresolved);
        DeadMember(member =>
        {
            var other = new MethodReference("Other", member.ReturnType, member.DeclaringType);
            other.GenericParameters.Add(new GenericParameter("T", other));
            member.ReturnType = other.GenericParameters[0];
        });
        Reject(Command("Entry", false), unsupported);
        DeadMember(member =>
        {
            var owner = member.DeclaringType;
            owner.GenericParameters.Add(new GenericParameter("T", owner));
            member.ReturnType = owner.GenericParameters[0];
        });
        Reject(Command("Entry", false), unresolved);
        DeadMember(member => member.ReturnType = new FunctionPointerType { ReturnType = member.ReturnType });
        Reject(Command("Entry", false), "Unsupported metadata signature: function pointer in a member reference");
        Console.WriteLine("PASS dead MemberRefs check the owner, convention, pin and nested signature types");
    }

    void DeadGenericCall(bool linkOther, Action<MethodDefinition, GenericInstanceMethod>? edit = null)
    {
        using var module = ModuleDefinition.ReadModule(originalApp);
        var method = Method(module, "Generic");
        var generic = method.Body;
        var call = generic.Instructions.Single(site => site.OpCode == OpCodes.Call);
        var target = (GenericInstanceMethod)call.Operand;
        edit?.Invoke(method, target);
        if (linkOther)
        {
            var tail = Method(module, "Entry").Body.GetILProcessor();
            tail.Emit(OpCodes.Ldarg_0);
            tail.Emit(OpCodes.Call, target);
            tail.Emit(OpCodes.Ret);
        }
        else
        {
            generic.Instructions.Insert(0, Instruction.Create(OpCodes.Ldarg_0));
            generic.Instructions.Insert(1, Instruction.Create(OpCodes.Ret));
        }
        module.Write(app);
    }

    void CheckMethodSpec(string source)
    {
        var control = NarrowEvidence(source, "method0_body_validated");
        var path = Path.Combine(directory, "DeadMethodSpec.lean");
        var leanPath = interfaceVerification.SessionLeanPath(interfaceLibrary);
        File.WriteAllText(path, control);
        Run([interfaceVerification.LeanExecutable, path], leanPath: leanPath);

        void RejectChange(string before, string after)
        {
            var changed = control.Replace(before, after, StringComparison.Ordinal);
            if (changed == control) throw new InvalidOperationException("Missing dead call evidence: " + before);
            File.WriteAllText(path, changed);
            var result = Execute([interfaceVerification.LeanExecutable, path], leanPath: leanPath);
            const string mismatch = "the decoded method does not match its body bytes or metadata";
            if (result.Code == 0 || !result.Output.Contains(mismatch, StringComparison.Ordinal))
                throw new InvalidOperationException("Expected dead MethodSpec rejection: " + result.Output);
        }

        using var module = ModuleDefinition.ReadModule(app);
        uint Token(string method) => Method(module, method).Body.Instructions.Select(site => site.Operand)
            .OfType<GenericInstanceMethod>().Single().MetadataToken.ToUInt32();
        RejectChange($"({Token("Generic")}, .call", $"({Token("GenericOverload")}, .call");
        RejectChange("ImportFixture.Lib, Version=", "ImportFixture.Bad, Version=");
        RejectChange("typeArguments := [.primitive .uint64]", "typeArguments := [.primitive .uint32]");
    }

    Calls(first: true, deadTail: false, other: false);
    Accept([1, 2]);
    Calls(first: true, deadTail: false, other: true);
    ImportUseFixtures.DuplicateCallRow(app, "ImportFixture.Application", "Entry");
    Accept([1, 2]);
    Calls(first: false, deadTail: true, other: false);
    Accept([]);
    CheckMemberReferences();

    DeadGenericCall(linkOther: false);
    CheckMethodSpec(Accept([], command: Command("Generic", false)));
    DeadGenericCall(linkOther: true);
    Accept([1]);
    Reject(Command("Generic", false), "External managed dependency");

    const string unsupported = "Unsupported unreachable external generic call";
    DeadGenericCall(false, (method, call) => call.GenericArguments[0] = method.Module.TypeSystem.String);
    Reject(Command("Generic", false), unsupported);
    DeadGenericCall(false, (_, call) => call.ElementMethod.HasThis = true);
    Reject(Command("Generic", false), unsupported);
    DeadGenericCall(false, (method, call) =>
    {
        var owner = new GenericInstanceType(call.DeclaringType);
        owner.GenericArguments.Add(method.Module.TypeSystem.UInt64);
        call.ElementMethod.DeclaringType = owner;
    });
    Reject(Command("Generic", false), unsupported);
    DeadGenericCall(false, (method, call) =>
    {
        var modifier = new TypeReference("System.Runtime.InteropServices", "InAttribute", method.Module,
            method.Module.TypeSystem.CoreLibrary);
        call.ElementMethod.ReturnType =
            new RequiredModifierType(modifier, new ByReferenceType(method.Module.TypeSystem.UInt64));
    });
    Reject(Command("Generic", false), "Custom modifiers are unsupported");
    DeadGenericCall(false, (method, call) =>
    {
        var site = method.Body.Instructions.Single(instruction => instruction.OpCode == OpCodes.Call);
        method.Body.GetILProcessor().InsertBefore(site, Instruction.Create(OpCodes.Ldnull));
        call.ElementMethod.Parameters.Add(new ParameterDefinition(call.DeclaringType));
    });
    Reject(Command("Generic", false), unsupported);
    DeadGenericCall(false, (method, call) =>
    {
        method.GenericParameters.Add(new GenericParameter("T", method));
        call.GenericArguments[0] = method.GenericParameters[0];
    });
    Reject(Command("Generic", false, "--type-argument", "System.UInt64"), unsupported);
    DeadGenericCall(false, (_, call) =>
        ((AssemblyNameReference)call.DeclaringType.Scope).Version = new Version(9, 0, 0, 0));
    Reject(Command("Generic", false, "--reference", library), "Pinned assembly does not match its reference");
    Console.WriteLine("PASS an unlinked MethodSpec binds its token, scope and arguments without a live import");

    // Only Entry links AddOne. Unrelated has its own empty import table.
    using (var module = ModuleDefinition.ReadModule(originalApp))
    {
        var entry = Method(module, "Entry").Body;
        var add = (MethodReference)entry.Instructions.Single(site => site.OpCode == OpCodes.Call).Operand;
        var other = Method(module, "Unrelated");
        var calls = entry.GetILProcessor();
        calls.InsertBefore(entry.Instructions[^1], calls.Create(OpCodes.Call, other));
        var tail = other.Body.GetILProcessor();
        tail.Emit(OpCodes.Ldarg_0);
        tail.Emit(OpCodes.Call, add);
        tail.Emit(OpCodes.Ret);
        module.Write(app);
    }
    Accept([1], callee: 2);
    Calls(first: true, deadTail: true, other: true);
    Accept([1]);
    const string unlinked = "Unreachable use of an imported member has no call link: System.UInt64 " +
        "ImportFixture.Library::AddOne(System.UInt64)";
    ImportUseFixtures.DuplicateCallRow(app, "ImportFixture.Application", "Entry");
    Reject(extract, unlinked);
    Calls(first: true, deadTail: true, other: false);
    Reject(extract, unlinked);
    Save();
    Reject(Command(), unlinked);
    Reset();
    Console.WriteLine("PASS imported call links agree with Lean for shared and distinct tokens");
}

void CheckExternalEffects(string proofRoot)
{
    Reset();
    File.Delete(sidecar);
    string manifest = Path.Combine(directory, "effects.json");
    string identityFile = Path.Combine(output, "identity.json");
    string extracted = Path.Combine(output, "Extracted.lean");
    string contractSource = Path.Combine(output, "ExtractedImports.lean");
    File.Delete(contractSource);
    const string member = "ImportFixture.Library::AddOne(System.UInt64)";
    const string signature = "System.UInt64 " + member;
    string assembly;
    string runtime;
    using (var module = ModuleDefinition.ReadModule(app))
    {
        assembly = module.AssemblyReferences.Single(reference => reference.Name == "ImportFixture.Lib").FullName;
        runtime = module.AssemblyReferences.Single(reference => reference.Name == "System.Runtime").FullName;
    }
    void Select(string owner, params string[] signatures)
    {
        var calls = signatures.Select(name => new { assembly = owner, signature = name, kind = "static" });
        var selection = new { schema = 1, opaqueTypes = Array.Empty<string>(), calls };
        File.WriteAllText(manifest, JsonSerializer.Serialize(selection));
    }
    string[] ExtractEffect() => Command("Entry", false, "--external-effects", manifest);
    string[] check = [.. cli, "check", output];
    string[] verify = [.. cli, "verify", output, "--proof", Path.Combine(fixture, "EffectCaller.lean")];
    JsonObject Identity() => JsonNode.Parse(File.ReadAllText(identityFile))!.AsObject();

    void Unchanged(string method, params string[] options)
    {
        Run(Command(method, false, options));
        var ordinary = File.ReadAllBytes(extracted);
        Run(Command(method, false, [.. options, "--external-effects", manifest]));
        Run(check);
        if (!File.ReadAllBytes(extracted).AsSpan().SequenceEqual(ordinary) ||
            Identity()["externalEffects"]!["bindings"]!.AsArray().Count != 0)
            throw new InvalidOperationException("An unused effect changed extraction of " + method);
    }

    Select(assembly, member);
    Reject(ExtractEffect(), "External effect requires a full signature");
    Select(assembly, signature, signature);
    Reject(ExtractEffect(), "Duplicate external effect");
    Select(runtime, signature);
    Reject(ExtractEffect(), "External effect assembly or signature mismatch");
    Select(assembly, "System.Int64 " + member);
    Reject(ExtractEffect(), "External effect assembly or signature mismatch");
    Select(assembly, "System.UInt64 ImportFixture.Library::AddOne(System.Int64)");
    Reject(ExtractEffect(), "External effect assembly or signature mismatch");

    Select(runtime, "System.Boolean System.UInt64::IsEvenInteger(System.UInt64)");
    Reject(Command("PrimitiveOwner", false, "--external-effects", manifest), "Unsupported external effect call");
    Select(runtime, "System.UInt64 System.Math::Max(System.UInt64,System.UInt64)");
    Unchanged("Builtin");
    Select(assembly, signature);
    Unchanged("Unrelated");
    Unchanged("Entry", "--reference", library);
    Save();
    Reject(Command("Entry", false, "--external-effects", manifest, "--import-sha256",
        "ImportFixture.Lib=" + expectedHash), "independently supplied interface digest");
    // An adjacent sidecar without a selected import or pin must not change the chosen effect.
    Run(ExtractEffect());
    Run(check);
    var recorded = Identity();
    var effects = recorded["externalEffects"]!;
    var binding = effects["bindings"]!.AsArray().Single()!;
    if (effects["sha256"]!.GetValue<string>() != Sha(manifest) ||
        effects["path"]!.GetValue<string>() != "../effects.json" ||
        binding["slot"]!.GetValue<int>() != 0 || binding["assembly"]!.GetValue<string>() != assembly ||
        binding["signature"]!.GetValue<string>() != signature || binding["contractConstant"] is not null ||
        recorded["imports"]!.AsArray().Count != 0 || File.Exists(contractSource) ||
        DirectLinks(File.ReadAllText(extracted), 1).Length != 1)
        throw new InvalidOperationException("The selected call must use one typed slot without a premise.");

    File.AppendAllText(manifest, " ");
    Reject(check, "External effects manifest digest mismatch");
    Reject(verify, "External effects manifest digest mismatch");
    Select(assembly, signature);
    var original = File.ReadAllText(identityFile);
    binding["identity"] = "another target";
    File.WriteAllText(identityFile, recorded.ToJsonString());
    Reject(check, "external effect bindings differ");
    Reject(verify, "external effect bindings differ");
    File.WriteAllText(identityFile, original);
    // A rebuilt caller can stop reaching the selected method. Full verification stops at preflight.
    using (var changed = ModuleDefinition.ReadModule(new MemoryStream(File.ReadAllBytes(app))))
    {
        var entry = changed.GetType("ImportFixture.Application").Methods.Single(method => method.Name == "Entry");
        var call = entry.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Call);
        call.OpCode = OpCodes.Nop;
        call.Operand = null;
        changed.Write(app);
    }
    Reject(check, "assembly has changed since extraction");
    Reject([.. verify, "--force-full-verify"], "Full verification requires at least one contract import");
    Run(check);
    if (Identity()["externalEffects"]!["bindings"]!.AsArray().Count != 0)
        throw new InvalidOperationException("Refresh kept a call that the rebuilt caller no longer reaches.");
    File.Copy(originalApp, app, true);
    Reject([.. verify, "--force-full-verify"], "Full verification cannot discharge external effects");
    Run(check);
    string exportPath = Path.Combine(directory, "effect-export.json");
    var export = new
    {
        schema = 1, assembly = app, proofRoot,
        @interface = new[] { new { module = interfaceModule, source = Path.Combine(fixture, "ImportFixture.lean") } },
        exports = new[] { new { method = "ImportFixture.Application::Entry(ulong)", artifact = output,
            contract = "ImportFixture.addOne", theorem = "ExampleProof.correctness" } }
    };
    File.WriteAllText(exportPath, JsonSerializer.Serialize(export));
    Reject([.. cli, "export-contracts", exportPath], "Contract export rejects external effects without a contract");
    Run(verify);
    var verifiedEffects = JsonNode.Parse(File.ReadAllText(Path.Combine(output, "verified.json")))!
        ["externalEffects"]!.AsObject();
    var selection = Identity()["externalEffects"]!;
    if (verifiedEffects.ContainsKey("path") ||
        !JsonNode.DeepEquals(verifiedEffects["sha256"], selection["sha256"]) ||
        !JsonNode.DeepEquals(verifiedEffects["bindings"], selection["bindings"]))
        throw new InvalidOperationException("The verification report must include the path-free effect selection.");

    Select(assembly, "System.UInt64 ImportFixture.Library::AddOne(System.Int64)");
    Run(Command());
    var contractOnly = File.ReadAllBytes(extracted);
    Run(Command(extra: ["--external-effects", manifest]));
    Run(check);
    if (!File.ReadAllBytes(extracted).AsSpan().SequenceEqual(contractOnly) ||
        Identity()["externalEffects"]!["bindings"]!.AsArray().Count != 0)
        throw new InvalidOperationException("An unused overload changed the contracted call.");

    Select(assembly, "System.UInt64 ImportFixture.Library::Twice(System.UInt64)");
    Reject(Command("GenericOverload", true, "--external-effects", manifest), "Contract export not present");
    Run(Command("Mixed", true, "--external-effects", manifest));
    Run(check);
    recorded = Identity();
    binding = recorded["externalEffects"]!["bindings"]!.AsArray().Single()!;
    string mixed = File.ReadAllText(extracted);
    if (binding["slot"]!.GetValue<int>() != 1 || binding["contractConstant"] is not null ||
        recorded["imports"]!.AsArray().Single()!["slot"]!.GetValue<int>() != 0 ||
        DirectLinks(mixed, 1).Length != 1 || DirectLinks(mixed, 2).Length != 1 ||
        !File.ReadAllText(contractSource).Contains("ImportFixture.addOne linked 1", StringComparison.Ordinal))
        throw new InvalidOperationException("Only the exported method should require a contract.");

    Select(assembly, signature);
    Run(Command(extra: ["--external-effects", manifest]));
    Run(check);
    recorded = Identity();
    binding = recorded["externalEffects"]!["bindings"]!.AsArray().Single()!;
    var summary = recorded["imports"]!.AsArray().Single()!;
    if (binding["contractConstant"]!.GetValue<string>() != "ImportFixture.addOne" ||
        !JsonNode.DeepEquals(binding["slot"], summary["slot"]) ||
        DirectLinks(File.ReadAllText(extracted), 1).Length != 1 ||
        !File.ReadAllText(contractSource).Contains("ImportFixture.addOne linked 1", StringComparison.Ordinal))
        throw new InvalidOperationException("An effect and its contract must share the same conditional slot.");
    Run([.. cli, "verify", output, "--proof", Path.Combine(fixture, "Caller.lean")]);
    Console.WriteLine("PASS exact external effects and shared contract bindings");
}

if (args.Contains("--interface-reuse-only", StringComparer.Ordinal))
{
    CheckInterfaceReuse();
    return;
}

CheckImportUses();
if (args is ["--import-uses-only"]) return;
Reset();
File.Delete(sidecar);
Reject(Command(includeImport: false), "Next: supply --import");
Save();
Reject([.. cli, "extract", app, "ImportFixture.Application::Entry(ulong)", output, "--import", sidecar], "independently supplied SHA-256");
Run(Command(includeImport: false, extra: ["--import-sha256", "ImportFixture.Lib=" + expectedHash, "--import-interface-sha256", "ImportFixture.Lib=" + expectedInterfaceHash]));
string marker = Path.Combine(directory, "interface-code-executed");
File.Delete(marker);
contract["interfaceModules"]![0]!["source"] = contract["interfaceModules"]![0]!["source"]!.GetValue<string>() +
    "\nrun_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile " + JsonSerializer.Serialize(marker) + " \"executed\"\n";
Save(updatePin: false);
Reject(Command(), "Import interface SHA-256 mismatch");
if (File.Exists(marker)) throw new InvalidOperationException("Unpinned interface executed before rejection.");
Reset();
Reject([.. cli, "extract", app, "ImportFixture.Application::Entry(ulong)", output, "--import", sidecar,
    "--import-sha256", "ImportFixture.Lib=" + expectedHash], "independently supplied interface digest");
string alternate = Path.Combine(directory, "alternate-implementation.dll");
File.Copy(library, alternate, true);
Run(Command(extra: ["--import-implementation", "ImportFixture.Lib=" + alternate]));
Run([.. cli, "check", output]);
CheckBlockersAdmission();
Run(Command());
Run([.. cli, "check", output]);
JsonElement identity = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "identity.json")));
foreach (string path in identity.GetProperty("imports").EnumerateArray()
    .SelectMany(binding => new[] { binding.GetProperty("implementationPath").GetString()!, binding.GetProperty("sidecarPath").GetString()! })
    .Append(identity.GetProperty("assemblyPath").GetString()!))
    if (path.Contains('\\') || Path.IsPathRooted(path))
        throw new InvalidOperationException("Extraction paths must be portable and relative: " + path);
string identityPath = Path.Combine(output, "identity.json");
string currentIdentity = File.ReadAllText(identityPath);
JsonObject oldIdentity = JsonNode.Parse(currentIdentity)!.AsObject();
oldIdentity["schema"] = 3;
File.WriteAllText(identityPath, oldIdentity.ToJsonString());
Reject([.. cli, "check", output], "Unsupported extraction manifest schema; run leancil extract again.");
File.WriteAllText(identityPath, currentIdentity);
string generated = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
if (identity.GetProperty("schema").GetInt32() != 4 || identity.GetProperty("imports").GetArrayLength() != 1 ||
    DirectLinks(generated, 1).Length == 0 || generated.Contains(expectedHash, StringComparison.Ordinal) ||
    !File.ReadAllText(Path.Combine(output, "ExtractedImports.lean")).Contains("@_root_.CIL.Safety.MethodContract.Holds _ _ _root_.ImportFixture.addOne linked 1", StringComparison.Ordinal))
    throw new InvalidOperationException("Import slot, conditional contract or implementation-independent extraction missing.");
string deletedProofs = Path.Combine(directory, "deleted-library-proofs");
Directory.CreateDirectory(deletedProofs);
File.WriteAllText(Path.Combine(deletedProofs, "LibraryProof.lean"), "not supplied to the consumer");
Directory.Delete(deletedProofs, true);
string freshCache = Path.Combine(directory, "empty-cache-" + Guid.NewGuid().ToString("N"));
string trace = Path.Combine(directory, "fresh-trace-" + Guid.NewGuid().ToString("N"));
string? savedCache = Environment.GetEnvironmentVariable("LEANCIL_CACHE_DIR");
string? savedTrace = Environment.GetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY");
string verified;
try
{
    Environment.SetEnvironmentVariable("LEANCIL_CACHE_DIR", freshCache);
    Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", trace);
    verified = Run([.. cli, "verify", output, "--proof", Path.Combine(fixture, "Caller.lean"), "--fresh"]);
}
finally
{
    Environment.SetEnvironmentVariable("LEANCIL_CACHE_DIR", savedCache);
    Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", savedTrace);
}
JsonElement[] stages = Directory.EnumerateFiles(trace, "*.jsonl").SelectMany(File.ReadLines)
    .Select(line => JsonSerializer.Deserialize<JsonElement>(line)).ToArray();
if (!stages.Any(stage => stage.GetProperty("stage").GetString() == "Selecting certified library scope" &&
        stage.GetProperty("cwd").GetString() == Path.GetFullPath(output) &&
        stage.GetProperty("command")[0].GetString() == "whole"))
    throw new InvalidOperationException("An imported contract did not request the whole certified library.");
if (stages.Any(stage => stage.GetProperty("command").EnumerateArray().Any(argument =>
        argument.GetString()!.StartsWith(deletedProofs, StringComparison.Ordinal))) ||
    stages.Any(stage => stage.GetProperty("command").EnumerateArray().Any(argument => argument.GetString() == "extract")))
    throw new InvalidOperationException("Fresh caller verification obtained library implementation proofs or extracted Lib.");
if (!stages.Where(stage => stage.GetProperty("exitCode").GetInt32() == 0 &&
        stage.GetProperty("stage").GetString()!.Contains("kernel replay", StringComparison.OrdinalIgnoreCase))
    .SelectMany(stage => File.ReadLines(Path.Combine(trace, stage.GetProperty("transcript").GetString()!)))
    .Where(line => line.StartsWith('{'))
    .Select(line => JsonSerializer.Deserialize<JsonElement>(line))
    .Any(record => record.TryGetProperty("module", out JsonElement module) &&
        module.GetString() == interfaceModule))
    throw new InvalidOperationException("Fresh caller verification did not independently replay the published interface declarations.");
if (!verified.Contains("Conditional verification: assumes _root_.CIL.Safety.MethodContract.Holds _root_.ImportFixture.addOne linked 1", StringComparison.Ordinal))
    throw new InvalidOperationException("Verification did not disclose imported contract premises.");
JsonElement report = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "verified.json")));
if (report.GetProperty("schema").GetInt32() != CertificateSchema ||
    report.GetProperty("contractImports").GetArrayLength() != 1 ||
    report.GetProperty("imports")[0].GetProperty("acceptedVia").GetString() != "published-certification" ||
    !report.GetProperty("imports")[0].GetProperty("deploymentObligation").GetString()!.Contains("exact implementation bytes", StringComparison.Ordinal))
    throw new InvalidOperationException("Verification report omitted imported contract premises.");
// No pinned digest covers certification text, so the report must not present it as authenticated.
if (!report.GetProperty("imports")[0].TryGetProperty("certificationAuthenticated", out JsonElement authenticated) || authenticated.GetBoolean() ||
    !report.GetProperty("imports")[0].TryGetProperty("sidecarSha256", out JsonElement sidecarDigest) || sidecarDigest.GetString() != Sha(sidecar) ||
    !verified.Contains("Published certification (unauthenticated sidecar record, sidecar SHA-256 " + Sha(sidecar) + ")", StringComparison.Ordinal))
    throw new InvalidOperationException("Verification presented unpinned certification text without its sidecar provenance: " + verified);

string replacementInterface = interfaceSource.Replace("output = input + 1", "output = input + 2", StringComparison.Ordinal);
string SubstitutionProof(string sourceFolder, string artifactPath, string markerPath)
{
    string replacementCommand = """
open Lean Elab Command in
run_cmd do
  let folder := SOURCE_FOLDER
  let source := folder / INTERFACE_SOURCE
  let artifact := folder / ARTIFACT_PATH
  let original ← IO.FS.readFile source
  try
    IO.FS.writeFile source REPLACEMENT_SOURCE
    let compiled ← IO.Process.output {
      cmd := LEAN_EXECUTABLE
      args := #["--root=" ++ folder.toString, "-o", artifact.toString, source.toString] }
    if compiled.exitCode != 0 then
      throwError "Interface substitution compile failed: {compiled.stdout} {compiled.stderr}"
  finally
    IO.FS.writeFile source original
  IO.FS.writeFile SUBSTITUTION_MARKER "replaced"

""".Replace("REPLACEMENT_SOURCE", JsonSerializer.Serialize(replacementInterface), StringComparison.Ordinal)
    .Replace("LEAN_EXECUTABLE", JsonSerializer.Serialize(interfaceVerification.LeanExecutable), StringComparison.Ordinal)
    .Replace("SUBSTITUTION_MARKER", JsonSerializer.Serialize(markerPath), StringComparison.Ordinal)
    .Replace("SOURCE_FOLDER", sourceFolder, StringComparison.Ordinal)
    .Replace("ARTIFACT_PATH", JsonSerializer.Serialize(artifactPath), StringComparison.Ordinal)
    .Replace("INTERFACE_SOURCE", JsonSerializer.Serialize(interfaceModule + ".lean"), StringComparison.Ordinal);
    return "import Lean\n" + File.ReadAllText(Path.Combine(fixture, "Caller.lean"))
        .Replace("namespace ExampleProof", replacementCommand + "namespace ExampleProof", StringComparison.Ordinal);
}
void RejectSubstitution(string proofPath, string sourceFolder, string artifactPath, params string[] options)
{
    string substitutionMarker = Path.Combine(directory, "interface-substitution-" + Guid.NewGuid().ToString("N"));
    string originalProof = SubstitutionProof(sourceFolder, artifactPath, substitutionMarker);
    File.WriteAllText(proofPath, originalProof);
    (int Code, string Output, string Stdout, string Stderr) substitution = Execute([.. cli, "verify", output, "--proof", proofPath, "--fresh", .. options]);
    if (substitution.Code != 1 || !substitution.Output.Contains("Published contract interface artifacts changed after their closure audit", StringComparison.Ordinal) ||
        !File.Exists(substitutionMarker) || File.Exists(Path.Combine(output, "verified.json")) ||
        File.ReadAllText(Path.Combine(output, interfaceModule + ".lean")) != interfaceSource || File.ReadAllText(proofPath) != originalProof)
        throw new InvalidOperationException("An elaborator replaced audited interface artifacts without rejection, or changed original sources: " + substitution.Output);
}
RejectSubstitution(Path.Combine(directory, "SubstitutedInterface.lean"),
    "(System.FilePath.mk (← getFileName)).parent.getD \".\"", interfaceModule + ".olean");
Console.WriteLine("PASS single-file verification rejects elaborator substitution of audited interface artifacts with unchanged sources");

string originalInterface = contract["interfaceModules"]![0]!["source"]!.GetValue<string>();
string selectedProof = Path.Combine(directory, "SelectedCaller.lean");
string selectedProofSource = File.ReadAllText(Path.Combine(fixture, "Caller.lean"));
File.WriteAllText(selectedProof, selectedProofSource);
string substitutedSourceMarker = Path.Combine(directory, "proof-source-substitution");
File.Delete(substitutedSourceMarker);
string weakerProof = """
import ExtractedImports
namespace ExampleProof
theorem correctness : CIL.Safety.HoldsGiven Extracted.program Extracted.ImportsHold (fun _ => True) := by
  intro linked links imported
  trivial
#print axioms correctness
end ExampleProof
""";
contract["interfaceModules"]![0]!["source"] = "import Lean\n" + originalInterface + $$"""

open Lean Elab Command in
run_cmd do
  let folder := (System.FilePath.mk (<- getFileName)).parent.getD "."
  IO.FS.writeFile (folder / "Proof.lean") {{JsonSerializer.Serialize(weakerProof)}}
  IO.FS.writeFile {{JsonSerializer.Serialize(substitutedSourceMarker)}} "rewritten"
""";
Save();
Run(Command());
string sourceAttackCache = Path.Combine(directory, "proof-source-cache-" + Guid.NewGuid().ToString("N"));
string? previousSourceAttackCache = Environment.GetEnvironmentVariable("LEANCIL_CACHE_DIR");
try
{
    Environment.SetEnvironmentVariable("LEANCIL_CACHE_DIR", sourceAttackCache);
    (int Code, string Output, string Stdout, string Stderr) sourceAttack =
        Execute([.. cli, "verify", output, "--proof", selectedProof]);
    bool proofReceipt = Directory.Exists(sourceAttackCache) && Directory.EnumerateFiles(sourceAttackCache, "receipt.json", SearchOption.AllDirectories)
        .Any(path => JsonSerializer.Deserialize<Dictionary<string, string>>(File.ReadAllText(path))!.Keys
            .Any(name => name.StartsWith("Proof.olean", StringComparison.Ordinal)));
    if (sourceAttack.Code != 1 ||
        !sourceAttack.Output.Contains("Proof sources changed during verification: Proof.lean", StringComparison.Ordinal) ||
        !File.Exists(substitutedSourceMarker) || File.ReadAllText(selectedProof) != selectedProofSource ||
        File.Exists(Path.Combine(output, "verified.json")) || proofReceipt)
        throw new InvalidOperationException("A pinned interface substituted the selected proof source or left a report or proof receipt: " + sourceAttack.Output);
}
finally
{
    Environment.SetEnvironmentVariable("LEANCIL_CACHE_DIR", previousSourceAttackCache);
    Reset();
}
Console.WriteLine("PASS pinned interface proof-source substitution rejects with unchanged original proof and no report or proof receipt");
Run(Command());
contract["interfaceModules"]![0]!["source"] = "  /- outer /- nested -/ -/ import ZContractBase\n" +
    originalInterface + "\nexample : ZContractHeader.token = 7 := rfl\n";
contract["interfaceModules"]!.AsArray().Add(new JsonObject
{
    ["name"] = "ZContractBase",
    ["source"] = """
module
  public /- outer /- nested -/ -/ import ZContractData
  public meta /- outer /- nested -/ -/ import ZContractMeta

public section
def ZContractHeader.token : Nat := ZContractHeader.data
meta def ZContractHeader.metaToken : Nat := ZContractHeader.metaData
"""
});
contract["interfaceModules"]!.AsArray().Add(new JsonObject
{
    ["name"] = "ZContractData",
    ["source"] = "module\npublic section\ndef ZContractHeader.data : Nat := 7\n"
});
contract["interfaceModules"]!.AsArray().Add(new JsonObject
{
    ["name"] = "ZContractMeta",
    ["source"] = "module\npublic section\nmeta def ZContractHeader.metaData : Nat := 3\n"
});
Save();
Run(Command());
Run([.. cli, "verify", output, "--proof", Path.Combine(fixture, "Caller.lean"), "--fresh"]);
Console.WriteLine("PASS interface modules compile in parsed dependency order with public/meta imports and nested comments");
Reset();
contract["interfaceModules"]![0]!["source"] = """
import CIL.Safety.Imports
namespace Fake
 def contract : Nat := 0
 def contract.Holds (_linked : CIL.Program) (_slot : Nat) : Prop := True
end Fake
""";
contract["exports"]![0]!["contractConstant"] = "Fake.contract";
Save();
Run(Command());
string fakeCaller = Path.Combine(directory, "FakeCaller.lean");
File.WriteAllText(fakeCaller, """
import ExtractedImports
namespace ExampleProof
 theorem correctness : CIL.Safety.HoldsGiven Extracted.program Extracted.ImportsHold (fun _ => True) := by
   intro linked links imported
   trivial
end ExampleProof
""");
(int Code, string Output, string Stdout, string Stderr) fakeResult = Execute([.. cli, "verify", output, "--proof", fakeCaller]);
if (fakeResult.Code != 1 || !fakeResult.Output.Contains("Application type mismatch", StringComparison.Ordinal) ||
    !fakeResult.Output.Contains("ExtractedImports.lean", StringComparison.Ordinal) || File.Exists(Path.Combine(output, "verified.json")))
    throw new InvalidOperationException("Fake field-notation Holds did not fail canonical contract typing or left a verification report: " + fakeResult.Output);
Console.WriteLine("PASS generated import assumptions reject a fake contract with a user-defined Holds predicate");
Reset();
contract["interfaceModules"]![0]!["source"] = originalInterface + """

namespace Fake
 def contract : Nat := 0
end Fake
namespace Extracted.Fake
 def contract : _root_.CIL.Safety.MethodContract _root_.CIL.W64 _root_.CIL.W64 := _root_.ImportFixture.addOne
end Extracted.Fake
""";
contract["exports"]![0]!["contractConstant"] = "Fake.contract";
Save();
Run(Command());
fakeResult = Execute([.. cli, "verify", output, "--proof", fakeCaller]);
if (fakeResult.Code != 1 || !fakeResult.Output.Contains("Application type mismatch", StringComparison.Ordinal) ||
    !fakeResult.Output.Contains("ExtractedImports.lean", StringComparison.Ordinal) || File.Exists(Path.Combine(output, "verified.json")))
    throw new InvalidOperationException("An Extracted namespace constant replaced the selected root contract: " + fakeResult.Output);
Reset();
contract["interfaceModules"]![0]!["source"] = originalInterface + """

namespace Extracted.CIL.Safety.MethodContract
 def Holds {I O : Type} (_contract : _root_.CIL.Safety.MethodContract I O)
     (_program : _root_.CIL.Program) (_slot : Nat) : Prop := True
end Extracted.CIL.Safety.MethodContract
""";
Save();
Run(Command());
string shadowCaller = Path.Combine(directory, "ShadowCaller.lean");
File.WriteAllText(shadowCaller, """
import ExtractedImports
example (linked : _root_.CIL.Program) :
    _root_.Extracted.ImportsHold linked =
      _root_.CIL.Safety.MethodContract.Holds _root_.ImportFixture.addOne linked 1 := by rfl
namespace ExampleProof
 theorem correctness : _root_.CIL.Safety.HoldsGiven _root_.Extracted.program _root_.Extracted.ImportsHold (fun _ => True) := by
   intro linked links imported
   trivial
end ExampleProof
""");
Run([.. cli, "verify", output, "--proof", shadowCaller]);
Console.WriteLine("PASS generated import assumptions bind root framework predicates and root contract constants");
Reset();
Run(Command());

void RejectUnrelatedTheorem(string proof, params string[] options)
{
    (int Code, string Output, string Stdout, string Stderr) result = Execute([.. cli, "verify", output, "--proof", proof, .. options]);
    string[] diagnostics = ["Theorem statement mismatch: ExampleProof.correctness"];
    if (result.Code != 1 || diagnostics.Any(diagnostic => !result.Output.Contains(diagnostic, StringComparison.Ordinal)) ||
        File.Exists(Path.Combine(output, "verified.json")))
        throw new InvalidOperationException("Unrelated theorem did not fail the imported-claim audit or left a verification report: " + result.Output);
}

string unrelated = Path.Combine(directory, "Unrelated.lean");
File.WriteAllText(unrelated, "namespace ExampleProof\ntheorem correctness : True := by trivial\nend ExampleProof\n");
RejectUnrelatedTheorem(unrelated);
contract["interfaceModules"]![0]!["name"] = "ConsumerImportedContract";
Save();
Run(Command());
string package = Path.Combine(directory, "UnrelatedConsumer");
Directory.CreateDirectory(Path.Combine(package, "Client"));
string revision = Run(["git", "rev-parse", "HEAD"], Root).Trim();
File.WriteAllText(Path.Combine(package, "lakefile.toml"),
    $"name = \"unrelated_import_consumer\"\n[[require]]\nname = \"leancil\"\ngit = {JsonSerializer.Serialize(Root.Replace('\\', '/'))}\nrev = \"{revision}\"\n[[lean_lib]]\nname = \"Client\"\n");
File.Copy(At("lean-toolchain"), Path.Combine(package, "lean-toolchain"), true);
string consumerProof = Path.Combine(package, "Proof.lean");
File.Copy(unrelated, consumerProof, true);
Run(["lake", "update"], package);
string consumerTrace = Path.Combine(directory, "unrelated-consumer-trace-" + Guid.NewGuid().ToString("N"));
string? previousConsumerTrace = Environment.GetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY");
try
{
    Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", consumerTrace);
    RejectUnrelatedTheorem(consumerProof, "--proof-root", package, "--fresh");
}
finally { Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", previousConsumerTrace); }
JsonElement[] consumerStages = Directory.EnumerateFiles(consumerTrace, "*.jsonl").SelectMany(File.ReadLines)
    .Select(line => JsonSerializer.Deserialize<JsonElement>(line)).ToArray();
if (!consumerStages.Any(stage => stage.GetProperty("stage").GetString() == "Checking consumer contract interfaces and import assumptions" &&
    new[] { "+ExtractedImports:olean", "+ConsumerImportedContract:olean" }.All(target =>
        stage.GetProperty("command").EnumerateArray().Any(argument => argument.GetString() == target))))
    throw new InvalidOperationException("The caller audit did not build all import modules omitted by the unrelated proof.");
Console.WriteLine("PASS ordinary and consumer import audits reject unrelated theorems without verification reports");
Reset();
Run(Command());
File.Copy(Path.Combine(fixture, "Caller.lean"), consumerProof, true);
var conditional = Execute([.. cli, "verify", output, "--proof", consumerProof, "--proof-root", package,
    "--fresh", "--format", "json"]);
if (conditional.Code != 0) throw new InvalidOperationException(conditional.Output);
JsonElement graph = JsonSerializer.Deserialize<JsonElement>(conditional.Stdout).GetProperty("proofGraph");
JsonElement[] nodes = graph.GetProperty("nodes").EnumerateArray().ToArray();
JsonElement premise = nodes.Single(node => node.GetProperty("kind").GetString() == "import");
var certificatePath = Path.Combine(output, "verified.json");
var published = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(certificatePath))
    .GetProperty("imports").EnumerateArray().Single();
if (graph.GetProperty("schema").GetInt32() != 1 || graph.GetProperty("root").GetString() != "theorem" ||
    premise.GetProperty("evidence").GetString() != "published" ||
    published.GetProperty("acceptedVia").GetString() != "published-certification" ||
    published.GetProperty("slot").GetInt32() != 0 ||
    published.GetProperty("implementationSha256").GetString() != expectedHash ||
    !JsonElement.DeepEquals(premise.GetProperty("detail"), published) ||
    nodes.Any(node => node.GetProperty("kind").GetString() == "composition"))
    throw new InvalidOperationException("The conditional graph must preserve the published import as a premise.");
JsonElement importEdge = graph.GetProperty("edges").EnumerateArray().Single(edge =>
    edge.GetProperty("to").GetString() == premise.GetProperty("id").GetString());
if (importEdge.GetProperty("from").GetString() != "theorem" ||
    importEdge.GetProperty("relation").GetString() != "assumes")
    throw new InvalidOperationException("The caller assumes the import and has no proof discharging it.");
RejectSubstitution(consumerProof,
    "((System.FilePath.mk (← getFileName)).parent.getD \".\") / \".lake\" / \"packages\" / \"leancil_generated\"",
    ".lake/build/lib/lean/" + interfaceModule + ".olean", "--proof-root", package);
File.Copy(Path.Combine(fixture, "Caller.lean"), consumerProof, true);
Console.WriteLine("PASS consumer verification rejects post-audit interface artifact substitution with unchanged original sources");

foreach (bool consumer in new[] { false, true })
{
    Reset();
    string uncheckedMarker = Path.Combine(directory, "unchecked-interface-" + Guid.NewGuid().ToString("N"));
    contract["interfaceModules"]![0]!["source"] = "import Lean\n" + interfaceSource + """

set_option debug.skipKernelTC true in
run_cmd Lean.Elab.Command.liftCoreM <| Lean.addDecl <| .thmDecl {
  name := `UncheckedInterface.falsehood, levelParams := [],
  type := Lean.mkConst ``False, value := Lean.mkConst ``True.intro }
run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile UNCHECKED_MARKER "inserted"
""".Replace("UNCHECKED_MARKER", JsonSerializer.Serialize(uncheckedMarker), StringComparison.Ordinal);
    Save();
    Run(Command());
    string uncheckedProof = consumer ? consumerProof : Path.Combine(directory, "UncheckedInterfaceProof.lean");
    File.WriteAllText(uncheckedProof, """
import ExtractedImports
namespace ExampleProof
theorem correctness : CIL.Safety.HoldsGiven Extracted.program Extracted.ImportsHold (fun _ => False) := by
  intro linked links imported
  exact UncheckedInterface.falsehood
end ExampleProof
""");
    (int Code, string Output, string Stdout, string Stderr) uncheckedResult = Execute([.. cli, "verify", output,
        "--proof", uncheckedProof, "--fresh",
        .. consumer ? new[] { "--proof-root", package } : []]);
    if (uncheckedResult.Code != 1 || !uncheckedResult.Output.Contains("(kernel) declaration type mismatch", StringComparison.Ordinal) ||
        !uncheckedResult.Output.Contains("UncheckedInterface.falsehood", StringComparison.Ordinal) ||
        !File.Exists(uncheckedMarker) || File.Exists(Path.Combine(output, "verified.json")))
        throw new InvalidOperationException("Independent interface replay did not reject the elaborated unchecked declaration: " + uncheckedResult.Output);
}
File.Copy(Path.Combine(fixture, "Caller.lean"), consumerProof, true);
Console.WriteLine("PASS ordinary and consumer interface replay reject unchecked falsehoods without reports");
Reset();
Run(Command());
string falseCaller = Path.Combine(directory, "ImplicitFalse.lean");
File.WriteAllText(falseCaller, "import ExtractedImports\nnamespace ExampleProof\ntheorem correctness {h : False} :\n    CIL.Safety.HoldsGiven Extracted.program Extracted.ImportsHold (fun _ => False) := h.elim\nend ExampleProof\n");
(int Code, string Output, string Stdout, string Stderr) falseResult = Execute([.. cli, "verify", output, "--proof", falseCaller]);
if (falseResult.Code != 1 || !falseResult.Output.Contains("Theorem statement mismatch: ExampleProof.correctness", StringComparison.Ordinal) ||
    File.Exists(Path.Combine(output, "verified.json")))
    throw new InvalidOperationException("A claim behind an implicit False premise passed the conditional-claim audit: " + falseResult.Output);
Console.WriteLine("PASS a conditional claim behind an implicit False premise is not certified");
Reset();
using (ModuleDefinition module = ModuleDefinition.ReadModule(new MemoryStream(File.ReadAllBytes(app))))
{
    // Entry now adds two, so a proof that the caller meets addOne is false.
    MethodBody body = module.GetType("ImportFixture.Application").Methods.Single(method => method.Name == "Entry").Body;
    Instruction call = body.Instructions.Single(instruction => instruction.OpCode == OpCodes.Call);
    body.GetILProcessor().InsertAfter(call, Instruction.Create(OpCodes.Call, (MethodReference)call.Operand));
    module.Write(app);
}
contract["interfaceModules"]![0]!["source"] = originalInterface + "\ninstance (priority := high) retarget : OfNat Nat 1 := { ofNat := 0 }\n";
Save();
Run(Command());
string retargeted = Path.Combine(directory, "Retargeted.lean");
File.WriteAllText(retargeted, "import ExtractedImports\nnamespace ExampleProof\ntheorem correctness :\n    CIL.Safety.HoldsGiven Extracted.program Extracted.ImportsHold (fun linked => ImportFixture.addOne.Holds linked 0) := by\n  intro linked links imported\n  exact imported\nend ExampleProof\n");
(int Code, string Output, string Stdout, string Stderr) retargetResult = Execute([.. cli, "verify", output, "--proof", retargeted]);
if (retargetResult.Code != 1 || !retargetResult.Output.Contains("Constant value mismatch: Extracted.ImportsHold", StringComparison.Ordinal) ||
    File.Exists(Path.Combine(output, "verified.json")))
    throw new InvalidOperationException("An interface OfNat instance retargeted the import slot onto the caller: " + retargetResult.Output);
Console.WriteLine("PASS an interface numeral instance cannot retarget the import premise onto the caller");
Reset();
File.Delete(Path.Combine(output, "verification.json"));
// The olean audit rejects a weakened contract even when the sidecar retains its honest closure pin.
contract["interfaceModules"]![0]!["source"] = "import CIL.Interface.Closure\n" +
    interfaceSource.Replace("output = input + 1", "True", StringComparison.Ordinal) +
    "\n";
Save();
Run(Command());
Reject([.. cli, "verify", output, "--proof", Path.Combine(fixture, "Caller.lean"), "--fresh"], "canonical closure digest mismatch");
if (File.Exists(Path.Combine(output, "verified.json")))
    throw new InvalidOperationException("A forged closure left a verification report.");
Console.WriteLine("PASS the olean audit rejects a weakened contract against its pinned canonical closure");
Reset();
Run(Command());
File.AppendAllText(Path.Combine(output, interfaceModule + ".lean"), "\n");
Reject([.. cli, "check", output], "Stale or mismatched contract interface source");
Run(Command());
File.AppendAllText(library, "rebuilt");
Reject([.. cli, "check", output], "expected " + expectedHash + ", actual ");

foreach ((string Diagnostic, Action<JsonObject> Change) test in new (string, Action<JsonObject>)[]
{
    ("Unsupported contract export kind", value => value["exports"]![0]!["kind"] = "unrecognized"),
    ("Unsupported contract interface format", value => value["formatVersion"] = 3),
    ("Typed contract exports require definition, arguments, signature and layouts", value => value["formatVersion"] = 2),
    ("Unsupported contract interface format", value => value["semanticsVersion"] = 2),
    ("framework key mismatch", value => value["frameworkKey"] = new string('0', 64)),
    ("Invalid or duplicate contract dependency", value => value["dependencies"] = new JsonArray(new JsonObject
        { ["assemblyIdentity"] = "Other", ["implementationSha256"] = "bad", ["interfaceDigest"] = "bad" })),
    ("certified SHA-256 mismatch", value => value["implementationSha256"] = new string('0', 64)),
    ("assembly identity mismatch", value =>
    {
        AssemblyNameReference identity = AssemblyNameReference.Parse(value["assemblyIdentity"]!.GetValue<string>());
        identity.Version = new Version(99, 0, 0, 0);
        value["assemblyIdentity"] = identity.FullName;
    }),
    ("MVID mismatch", value => value["mvid"] = Guid.NewGuid().ToString()),
    ("target framework mismatch", value => value["targetFramework"] = ".NETCoreApp,Version=v9.0"),
    ("export not present", value => value["exports"]![0]!["identity"] = "Other::NoMethod"),
    ("matching visibility", value => value["exports"]![0]!["visibility"] = "protected"),
    ("signature counts mismatch", value => value["exports"]![0]!["parameterCount"] = 2),
    ("signature counts mismatch", value => value["exports"]![0]!["returnsValue"] = false),
    ("profile not listed", value => value["exports"]![0]!["profiles"] = new JsonArray("x64-sse42")),
    ("certification not present", value => value["certifications"] = new JsonArray()),
    ("Invalid or duplicate contract export", value => value["exports"] = new JsonArray()),
    ("certification binding mismatch", value => value["certifications"]![0]!["closureDigest"] = new string('0', 64)),
    ("Invalid or duplicate contract interface module", value => value["interfaceModules"]![0]!["name"] = "CIL.Types"),
    ("Invalid or duplicate contract interface module", value => value["interfaceModules"]![0]!["name"] = "../Escape"),
    ("Invalid or duplicate contract interface module", value => value["interfaceModules"]![0]!["name"] = "cil.Types"),
    ("Invalid or duplicate contract interface module", value => value["interfaceModules"]![0]!["name"] = "tests.Imports"),
    ("Invalid or duplicate contract interface module", value => value["interfaceModules"]![0]!["name"] = "Lake.Build"),
    ("Invalid or duplicate contract interface module", value => value["interfaceModules"]![0]!["name"] = "LeanCILContractClosureAudit"),
    ("Invalid or duplicate contract interface module", value => value["interfaceModules"]![0]!["name"] = "leancilProof"),
    ("Invalid or duplicate contract interface module", value => value["interfaceModules"]!.AsArray().Add(new JsonObject
    {
        ["name"] = value["interfaceModules"]![0]!["name"]!.GetValue<string>().ToLowerInvariant(),
        ["source"] = "def caseCollision : Nat := 0\n"
    })),
    ("Invalid or duplicate contract export", value => value["exports"]![0]!["contractConstant"] = "Bad;axiom"),
    ("Invalid or duplicate contract export", value => value["exports"]![0]!["contractConstant"] = "_root_.ImportFixture.addOne")
})
{
    Reset();
    test.Change(contract);
    Save();
    Reject(Command(), test.Diagnostic);
}
Reset();
contract["interfaceDigest"] = new string('0', 64);
Save(bind: false);
Reject(Command(), "interface digest mismatch");
Reset();
expectedHash = new string('0', 64);
Reject(Command(), "implementation SHA-256 mismatch: expected " + expectedHash);
Reset();
// Closed generic imports are supported, but this sidecar exports only AddOne.
foreach (string artifact in new[] { "Extracted.lean", "identity.json", "verified.json" })
    File.Delete(Path.Combine(output, artifact));
(int Code, string Output, string Stdout, string Stderr) unlistedGeneric = Execute(Command(method: "Generic"));
if (unlistedGeneric.Code != 1 ||
    !unlistedGeneric.Output.Contains("Contract export not present:", StringComparison.Ordinal) ||
    !unlistedGeneric.Output.Contains("ImportFixture.Library::Identity<System.UInt64>", StringComparison.Ordinal) ||
    new[] { "Extracted.lean", "identity.json", "verified.json" }.Any(artifact => File.Exists(Path.Combine(output, artifact))))
    throw new InvalidOperationException("An unlisted closed generic instance did not fail before emission: " + unlistedGeneric.Output);
foreach ((Action<MethodDefinition> Mutation, string Diagnostic) test in new (Action<MethodDefinition>, string)[]
{
    (method => { method.IsStatic = false; method.HasThis = true; }, "Contract definition not present or ambiguous:"),
    (method => method.IsVirtual = true, "must be static, non-virtual and public or protected"),
    (method => { method.IsPublic = false; method.IsPrivate = true; }, "must be static, non-virtual and public or protected")
})
{
    Reset();
    MutateLibrary(module => test.Mutation(module.GetType("ImportFixture.Library").Methods.Single(method => method.Name == "AddOne")));
    Reject(Command(), test.Diagnostic);
}
// An overload whose signature the importer cannot express is another method, not a rival definition.
Reset();
MutateLibrary(module =>
{
    TypeReference span = new("System", "Span`1", module, module.TypeSystem.CoreLibrary, true);
    span.GenericParameters.Add(new GenericParameter(span));
    GenericInstanceType spanOfUInt64 = new(span);
    spanOfUInt64.GenericArguments.Add(module.TypeSystem.UInt64);
    MethodDefinition overload = new("AddOne", MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig,
        module.TypeSystem.UInt64);
    overload.Parameters.Add(new ParameterDefinition("values", ParameterAttributes.None, spanOfUInt64));
    ILProcessor body = overload.Body.GetILProcessor();
    body.Emit(OpCodes.Ldc_I4_0);
    body.Emit(OpCodes.Conv_U8);
    body.Emit(OpCodes.Ret);
    module.GetType("ImportFixture.Library").Methods.Add(overload);
});
Run(Command());
foreach ((OpCode opcode, string diagnostic) in new[]
{
    (OpCodes.Callvirt, "callvirt requires an adjacent concrete constrained receiver"),
    (OpCodes.Newobj, "support call only"),
    (OpCodes.Ldftn, "support call only")
})
{
    Reset();
    using ModuleDefinition module = ModuleDefinition.ReadModule(new MemoryStream(File.ReadAllBytes(app)));
    module.GetType("ImportFixture.Application").Methods.Single(method => method.Name == "Entry")
        .Body.Instructions.Single(instruction => instruction.OpCode == OpCodes.Call).OpCode = opcode;
    module.Write(app);
    string rejectedOutput = Path.Combine(directory, "Reject-" + opcode.Code + "-" + Guid.NewGuid().ToString("N"));
    string[] command = Command();
    command[5] = rejectedOutput;
    (int Code, string Output, string Stdout, string Stderr) rejected = Execute(command);
    if (rejected.Code != 1 || !rejected.Output.Contains(diagnostic, StringComparison.Ordinal) ||
        !rejected.Output.Contains(opcode.Name, StringComparison.Ordinal) ||
        new[] { "Extracted.lean", "identity.json", "verified.json" }.Any(file => File.Exists(Path.Combine(rejectedOutput, file))))
        throw new InvalidOperationException("Unsupported import opcode was not rejected before extraction: " + rejected.Output);
}
Reset();
string stableInterface = contract["interfaceDigest"]!.GetValue<string>();
MutateLibrary(module => module.Mvid = Guid.NewGuid());
contract["mvid"] = Guid.NewGuid().ToString();
Save();
if (contract["interfaceDigest"]!.GetValue<string>() != stableInterface)
    throw new InvalidOperationException("Implementation identity changed the interface digest.");
Reset();
contract["interfaceModules"]![0]!["source"] = interfaceSource.Replace("output = input + 1", "output = input + 2", StringComparison.Ordinal);
Save();
Run(Command());
Reject([.. cli, "verify", output, "--proof", Path.Combine(fixture, "Caller.lean")], "canonical closure digest mismatch");
if (File.Exists(Path.Combine(output, "verified.json"))) throw new InvalidOperationException("Changed contract left a verification report.");
Reject([.. cli, "verify", output, "--proof", consumerProof, "--proof-root", package, "--fresh"], "canonical closure digest mismatch");
if (File.Exists(Path.Combine(output, "verified.json"))) throw new InvalidOperationException("Consumer closure rejection left a verification report.");
Reset();
contract["interfaceModules"]![0]!["source"] = interfaceSource + "\naxiom unpublishedAssumption : True\n";
Save();
Run(Command());
Reject([.. cli, "verify", output, "--proof", Path.Combine(fixture, "Caller.lean")], "contract interface");
Reject([.. cli, "verify", output, "--proof", consumerProof, "--proof-root", package, "--fresh"], "Axiom in contract interface: unpublishedAssumption");
if (File.Exists(Path.Combine(output, "verified.json"))) throw new InvalidOperationException("Consumer unused-axiom rejection left a verification report.");
Reset();
contract["isReferenceAssembly"] = true;
Save();
Run(Command());
Reject([.. cli, "verify", output, "--proof", Path.Combine(fixture, "Caller.lean")], "caller proof checked for authoring only");
if (File.Exists(Path.Combine(output, "verified.json"))) throw new InvalidOperationException("Reference-only input produced a verification report.");
Console.WriteLine("PASS canonical published contracts, fresh caller-only verification, reference authoring and import rejection paths");

foreach (string? adjacentSidecar in new[] { "{ not a contract interface", null })
{
    Reset();
    if (adjacentSidecar is not null) File.WriteAllText(sidecar, adjacentSidecar);
    Run([.. cli, "extract", app, "ImportFixture.Application::Unrelated(ulong)", output]);
    Run([.. cli, "check", output]);
    JsonElement unrelatedIdentity = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "identity.json")));
    if (unrelatedIdentity.GetProperty("imports").GetArrayLength() != 0 || unrelatedIdentity.GetProperty("importModules").EnumerateObject().Any())
        throw new InvalidOperationException("An adjacent sidecar of an uncalled library entered the extraction.");
}
Console.WriteLine("PASS adjacent sidecars of uncalled libraries need no pins and stay out of the extraction");

// A call into an undescribed assembly on a branch feature flow prunes has no link; it names an
// opaque owner, and the method runs without reaching it.
Reset();
File.Delete(sidecar);
using (ModuleDefinition module = ModuleDefinition.ReadModule(new MemoryStream(File.ReadAllBytes(app))))
{
    TypeDefinition application = module.GetType("ImportFixture.Application");
    MethodReference addOne = (MethodReference)application.Methods.Single(method => method.Name == "Entry")
        .Body.Instructions.Single(instruction => instruction.OpCode == OpCodes.Call).Operand;
    MethodAttributes attributes = MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig;
    MethodDefinition feature = new("DisabledFeature", attributes, module.TypeSystem.Boolean);
    feature.Body.GetILProcessor().Emit(OpCodes.Ldc_I4_0);
    feature.Body.GetILProcessor().Emit(OpCodes.Ret);
    MethodDefinition disabled = new("Disabled", attributes, module.TypeSystem.UInt64);
    disabled.Parameters.Add(new ParameterDefinition("value", ParameterAttributes.None, module.TypeSystem.UInt64));
    ILProcessor body = disabled.Body.GetILProcessor();
    Instruction skip = body.Create(OpCodes.Ldarg_0);
    body.Emit(OpCodes.Call, feature);
    body.Emit(OpCodes.Brfalse_S, skip);
    body.Emit(OpCodes.Ldarg_0);
    body.Emit(OpCodes.Call, addOne);
    body.Emit(OpCodes.Ret);
    body.Append(skip);
    body.Emit(OpCodes.Ret);
    application.Methods.Add(feature);
    application.Methods.Add(disabled);
    module.Write(app);
}
Run([.. cli, "extract", app, "ImportFixture.Application::Disabled(ulong)", output]);
string disabledProof = Path.Combine(directory, "Disabled.lean");
File.WriteAllText(disabledProof, """
    import Extracted

    namespace ExampleProof

    theorem correctness (value : CIL.W64) (memory : CIL.Safety.Memory) :
        (CIL.Safety.invoke Extracted.program 8 0 [.scalar (.i64 value)] memory).map Prod.snd =
          .ok [.scalar (.i64 value)] := rfl
    end ExampleProof
    """);
Run([.. cli, "verify", output, "--proof", disabledProof]);
Console.WriteLine("PASS an unlinked call on a pruned branch names an opaque owner");

// A modelled call into System.Runtime, which the platform table describes through another type, is refused when
// its owner's definition is removed; only an assembly the table describes nothing of names an opaque owner.
Reset();
using (ModuleDefinition module = ModuleDefinition.ReadModule(new MemoryStream(File.ReadAllBytes(app))))
{
    TypeDefinition application = module.GetType("ImportFixture.Application");
    IMetadataScope runtime = module.TypeSystem.CoreLibrary;
    MethodReference max = new("Max", module.TypeSystem.UInt64, new TypeReference("System", "Math", module, runtime));
    max.Parameters.Add(new ParameterDefinition(module.TypeSystem.UInt64));
    max.Parameters.Add(new ParameterDefinition(module.TypeSystem.UInt64));
    MethodReference popCount = new("PopCount", module.TypeSystem.Int32,
        new TypeReference("System.Numerics", "BitOperations", module, runtime));
    popCount.Parameters.Add(new ParameterDefinition(module.TypeSystem.UInt64));
    MethodDefinition platform = new("PlatformCalls",
        MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig, module.TypeSystem.UInt64);
    platform.Parameters.Add(new ParameterDefinition("value", ParameterAttributes.None, module.TypeSystem.UInt64));
    platform.Parameters.Add(new ParameterDefinition("other", ParameterAttributes.None, module.TypeSystem.UInt64));
    ILProcessor body = platform.Body.GetILProcessor();
    body.Emit(OpCodes.Ldarg_0);
    body.Emit(OpCodes.Call, popCount);
    body.Emit(OpCodes.Conv_U8);
    body.Emit(OpCodes.Ldarg_0);
    body.Emit(OpCodes.Ldarg_1);
    body.Emit(OpCodes.Call, max);
    body.Emit(OpCodes.Add);
    body.Emit(OpCodes.Ret);
    application.Methods.Add(platform);
    module.Write(app);
}
string platformOutput = Path.Combine(directory, "PlatformCalls");
Run([.. cli, "extract", app, "ImportFixture.Application::PlatformCalls(ulong,ulong)", platformOutput]);
RequireLeanFixtures("CIL.Extraction.Translation");
string platformEvidence = NarrowEvidence(File.ReadAllText(Path.Combine(platformOutput, "Extracted.lean")),
    "method0_body_validated");
string MathDefinition(string name) => $"0x{Convert.ToHexString(System.Text.Encoding.UTF8.GetBytes(name))})], kind := ";
if (!platformEvidence.Contains(MathDefinition("BitOperations"), StringComparison.Ordinal))
    throw new InvalidOperationException("The platform table does not describe System.Runtime through BitOperations.");
string mathSuffix = MathDefinition("Math");
var mathEntries = PlatformDefinition.Matches(platformEvidence)
    .Where(entry => entry.Groups["parts"].Value.EndsWith(mathSuffix, StringComparison.Ordinal)).ToArray();
if (mathEntries.Length != 1)
    throw new InvalidOperationException("Expected one System.Math platform definition.");
string controlPath = Path.Combine(directory, "PlatformCalls-control.lean");
File.WriteAllText(controlPath, platformEvidence);
var control = Execute(["lake", "env", "lean", controlPath], cwd: FixturePackage());
if (control.Code != 0)
    throw new InvalidOperationException("The unmodified platform call evidence was rejected: " + control.Output);
string forgedPath = Path.Combine(directory, "PlatformCalls-without-math.lean");
var mathEntry = mathEntries[0];
// Remove one adjacent comma, preferring the preceding one when the entry has both.
int removed = mathEntry.Length + (mathEntry.Groups["before"].Success ? 0 : mathEntry.Groups["after"].Length);
File.WriteAllText(forgedPath, platformEvidence.Remove(mathEntry.Index, removed));
var forged = Execute(["lake", "env", "lean", forgedPath], cwd: FixturePackage());
if (forged.Code == 0 ||
    !forged.Output.Contains("the decoded method does not match its body bytes or metadata", StringComparison.Ordinal))
    throw new InvalidOperationException("A modelled call whose owner's definition was removed was accepted: " +
        forged.Output);
Console.WriteLine("PASS a modelled platform call whose owner's definition is removed is refused");

Reset();
Run(Command());
foreach (JsonElement import in JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "identity.json"))).GetProperty("imports").EnumerateArray())
    foreach (string field in new[] { "implementationPath", "sidecarPath" })
        if (Path.IsPathRooted(import.GetProperty(field).GetString()!))
            throw new InvalidOperationException("identity.json records a machine-specific import path: " + field);
string moved = directory + "-moved";
if (Directory.Exists(moved)) Directory.Delete(moved, true);
Directory.CreateDirectory(moved);
foreach (string file in new[] { app, library, sidecar }) File.Copy(file, Path.Combine(moved, Path.GetFileName(file)));
CopyTree(output, Path.Combine(moved, "extraction"));
// A stale original must not be what the moved artifact checks against.
File.AppendAllText(library, "rebuilt");
Run([.. cli, "check", Path.Combine(moved, "extraction")]);
Directory.Delete(moved, true);
Console.WriteLine("PASS import paths resolve relative to a moved extraction");

Reset();
string pinnedSidecarPath = Path.Combine(directory, "pinned-sidecar", Path.GetFileName(sidecar));
Directory.CreateDirectory(Path.GetDirectoryName(pinnedSidecarPath)!);
File.Move(sidecar, pinnedSidecarPath, true);
string[] pinnedCommand = Command();
pinnedCommand[Array.IndexOf(pinnedCommand, sidecar)] = pinnedSidecarPath;
Run(pinnedCommand);
Run([.. cli, "check", output]);
// Sidecars that appear beside the App after extraction are outside the recorded import graph.
File.Copy(pinnedSidecarPath, sidecar, true);
Run([.. cli, "check", output]);
File.WriteAllText(sidecar, "{}");
Run([.. cli, "check", output]);
File.Delete(sidecar);
Directory.Delete(Path.GetDirectoryName(pinnedSidecarPath)!, true);
Console.WriteLine("PASS check ignores sidecars that appear beside the App after extraction");

Reset();
string pinnedInterface = interfaceSource + "\ndef ImportFixture.marker : Nat := 0\n";
string forgedInterface = interfaceSource + "\ndef ImportFixture.marker : Nat := 1\n";
string forgedOutput = Path.Combine(directory, "forged-extraction");
contract["interfaceModules"]![0]!["source"] = forgedInterface;
Save();
byte[] forgedSidecar = File.ReadAllBytes(sidecar);
string[] forgedCommand = Command();
forgedCommand[5] = forgedOutput;
Run(forgedCommand);
contract["interfaceModules"]![0]!["source"] = pinnedInterface;
Save();
Run(Command());
string markerProof = Path.Combine(directory, "MarkerCaller.lean");
File.WriteAllText(markerProof, File.ReadAllText(Path.Combine(fixture, "Caller.lean")) +
    "\nnamespace ExampleProof\ntheorem marker : ImportFixture.marker = 0 := rfl\nend ExampleProof\n");
string[] swappedFiles = ["identity.json", interfaceModule + ".lean"];
Dictionary<string, byte[]> pinnedFiles = swappedFiles.ToDictionary(file => file, file => File.ReadAllBytes(Path.Combine(output, file)));
Dictionary<string, byte[]> forgedFiles = swappedFiles.ToDictionary(file => file, file => File.ReadAllBytes(Path.Combine(forgedOutput, file)));
string swapCache = Path.Combine(directory, "swap-cache-" + Guid.NewGuid().ToString("N"));
string sharedCache = Environment.GetEnvironmentVariable("LEANCIL_CACHE_DIR") ??
    Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData), "LeanCIL", "libraries");
Directory.CreateDirectory(swapCache);
if (Directory.Exists(sharedCache))
    foreach (string candidate in Directory.EnumerateDirectories(sharedCache))
        if (File.Exists(Path.Combine(candidate, "cache-manifest.json")) && File.Exists(Path.Combine(candidate, "lakefile.toml")) &&
            Sha(Path.Combine(candidate, "lakefile.toml")) == Sha(At("lakefile.toml")))
            CopyTree(candidate, Path.Combine(swapCache, Path.GetFileName(candidate)));
string? savedSwapCache = Environment.GetEnvironmentVariable("LEANCIL_CACHE_DIR");
string? savedDisabled = Environment.GetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE");
bool swapped = false;
try
{
    Environment.SetEnvironmentVariable("LEANCIL_CACHE_DIR", swapCache);
    Environment.SetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE", null);
    using (Program swapping = new())
        swapping.Verify(app, "", "", markerProof, output, existingArtifacts: true, stage: value =>
        {
            // A self-consistent forged extraction appears after staging and is restored before the final check.
            if (value == "proof checking" && !swapped)
            {
                foreach ((string file, byte[] bytes) in forgedFiles) File.WriteAllBytes(Path.Combine(output, file), bytes);
                swapped = true;
            }
            else if (value == "theorem audit" && swapped)
                foreach ((string file, byte[] bytes) in pinnedFiles) File.WriteAllBytes(Path.Combine(output, file), bytes);
        });
    if (!swapped) throw new InvalidOperationException("Precondition: verification never reached the swap window.");
    File.WriteAllBytes(sidecar, forgedSidecar);
    // Receipts are keyed by this driver's policy, so the forged extraction is checked by the same driver.
    Exception? rejected = null;
    using (Program reuse = new())
        try { reuse.Verify(app, "", "", markerProof, forgedOutput, existingArtifacts: true); }
        catch (Exception error) { rejected = error; }
    if (rejected is null || File.Exists(Path.Combine(forgedOutput, "verified.json")))
        throw new InvalidOperationException("A proof checked against one interface certified another through its success receipt.");
}
finally
{
    Environment.SetEnvironmentVariable("LEANCIL_CACHE_DIR", savedSwapCache);
    Environment.SetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE", savedDisabled);
}
Console.WriteLine("PASS staged interface sources, proof keys and the report come from one identity.json snapshot");

Reset();
Run(Command());
string hashWindow = Path.Combine(directory, "hash-window");
Directory.CreateDirectory(hashWindow);
File.WriteAllText(Path.Combine(hashWindow, interfaceModule + ".lean"), interfaceSource.Replace("output = input + 1", "output = input + 2", StringComparison.Ordinal));
Run([interfaceVerification.LeanExecutable, "--root=" + hashWindow, "-o", Path.Combine(hashWindow, interfaceModule + ".olean"),
    Path.Combine(hashWindow, interfaceModule + ".lean")], leanPath: hashWindow + Path.PathSeparator + interfaceVerification.SessionLeanPath(interfaceLibrary));
byte[] unauditedArtifact = File.ReadAllBytes(Path.Combine(hashWindow, interfaceModule + ".olean"));
void RejectReplayWindowSwap(string expectedDiagnostic, Func<string?> locate, Action<Action<string>> verify)
{
    bool replaced = false;
    Exception? rejected = null;
    try
    {
        verify(value =>
        {
            // Replace the compiled interface immediately before its kernel replay.
            if (value != "kernel replay" || replaced || locate() is not string artifact) return;
            File.WriteAllBytes(artifact, unauditedArtifact);
            replaced = true;
        });
    }
    catch (Exception error) { rejected = error; }
    if (!replaced)
        throw new InvalidOperationException(
            "Precondition: verification never reached the interface replay window: " + rejected?.Message);
    if (rejected is null || !rejected.Message.Contains(expectedDiagnostic, StringComparison.Ordinal) ||
        File.Exists(Path.Combine(output, "verified.json")))
        throw new InvalidOperationException("Incorrect rejection of an interface olean replaced before replay: " + rejected?.Message);
}
string? savedHashCache = Environment.GetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE");
try
{
    Environment.SetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE", "true");
    // A directory a killed run left behind holds an interface olean too, and must not be mistaken for this run's.
    string staleProof = Path.Combine(output, "proof-" + Guid.NewGuid().ToString("N"));
    Directory.CreateDirectory(staleProof);
    File.WriteAllBytes(Path.Combine(staleProof, interfaceModule + ".olean"), unauditedArtifact);
    // This run's directory is the one the listing taken before the step lacks, whatever the file system's clock.
    HashSet<string> earlierProofs = [.. new DirectoryInfo(output).EnumerateDirectories("proof-*")
        .Select(earlier => earlier.FullName)];
    try
    {
        RejectReplayWindowSwap("Published contract canonical closure digest mismatch: ImportFixture.addOne",
            () => new DirectoryInfo(output).EnumerateDirectories("proof-*")
                .Where(fresh => !earlierProofs.Contains(fresh.FullName))
                .Select(fresh => Path.Combine(fresh.FullName, interfaceModule + ".olean"))
                .SingleOrDefault(File.Exists),
            stage =>
            {
                using Program single = new();
                single.Verify(app, "", "", Path.Combine(fixture, "Caller.lean"), output, existingArtifacts: true,
                    stage: stage);
            });
    }
    finally { Directory.Delete(staleProof, recursive: true); }
    Console.WriteLine("PASS single-file verification binds interface oleans before their closure audit");
    // A token in the proof tells this session apart from concurrent consumer sessions.
    string token = Guid.NewGuid().ToString("N");
    File.WriteAllText(consumerProof, File.ReadAllText(Path.Combine(fixture, "Caller.lean")) + "\n-- " + token + "\n");
    DateTime started = DateTime.UtcNow.AddSeconds(-1);
    RejectReplayWindowSwap("changed after their closure audit", () => new DirectoryInfo(Path.GetTempPath()).EnumerateDirectories("leancil-consumer-*")
            .Where(session => session.CreationTimeUtc >= started && session.Name.Length == "leancil-consumer-".Length + 32 &&
                session.EnumerateFiles("*.lean").Any(file => File.ReadAllText(file.FullName).Contains(token, StringComparison.Ordinal)))
            .Select(session => Path.Combine(session.FullName, ".lake/packages/leancil_generated/.lake/build/lib/lean", interfaceModule + ".olean"))
            .SingleOrDefault(File.Exists),
        stage => { using Program consumer = new(); consumer.VerifyConsumer(app, consumerProof, output, "ExampleProof.correctness", package, null, stage); });
    File.Copy(Path.Combine(fixture, "Caller.lean"), consumerProof, true);
    Console.WriteLine("PASS consumer verification binds interface oleans before their closure audit");
}
finally { Environment.SetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE", savedHashCache); }

Reset();
contract["isReferenceAssembly"] = true;
Save();
string referenceOutput = Path.Combine(directory, "reference-extraction");
string[] referenceCommand = Command();
referenceCommand[5] = referenceOutput;
Run(referenceCommand);
string? savedReferenceCache = Environment.GetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE");
try
{
    Environment.SetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE", null);
    using Program sequence = new();
    Exception? authoring = null;
    try { sequence.Verify(app, "", "", Path.Combine(fixture, "Caller.lean"), referenceOutput, existingArtifacts: true); }
    catch (Exception error) { authoring = error; }
    if (authoring is null || !authoring.Message.Contains("caller proof checked for authoring only", StringComparison.Ordinal))
        throw new InvalidOperationException("Precondition: the reference-only request must stop at authoring: " + authoring);
    Reset();
    Run(Command());
    sequence.Verify(app, "", "", Path.Combine(fixture, "Caller.lean"), output, existingArtifacts: true);
    if (!sequence.UseSuccessCache)
        throw new InvalidOperationException("A reference-only request disabled success receipts for a later implementation-bound request.");
}
finally { Environment.SetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE", savedReferenceCache); }
Console.WriteLine("PASS reference-only authoring disables success receipts only for its own request");
CheckInterfaceReuse();
CheckExternalEffects(package);

// `blockers` admits exactly what `extract` accepts with a contract import named, discovered or listed in its manifest.
void CheckBlockersAdmission()
{
    string[] methods = ["Entry", "Generic", "Unrelated"];
    string[] hashes = ["--import-sha256", "ImportFixture.Lib=" + expectedHash,
        "--import-interface-sha256", "ImportFixture.Lib=" + expectedInterfaceHash];
    string manifest = Path.Combine(directory, "blockers-manifest.json");
    string report = Path.Combine(directory, "blockers.json");
    string extracted = Path.Combine(directory, "blockers-extraction");
    object entries = methods.Select(method => new { signature = $"ImportFixture.Application::{method}(ulong)",
        profile = "scalar" }).ToArray();
    var cases = new (string Name, object Manifest, string[] Blockers, string[] Extract)[]
    {
        ("named", new { entries }, ["--import", sidecar, .. hashes], ["--import", sidecar, .. hashes]),
        ("discovered", new { entries }, hashes, hashes),
        ("unpinned", new { entries }, [], []),
        ("manifest", new
        {
            entries, imports = new[] { Path.GetFileName(sidecar) },
            importSha256 = new Dictionary<string, string> { ["ImportFixture.Lib"] = expectedHash },
            importInterfaceSha256 = new Dictionary<string, string> { ["ImportFixture.Lib"] = expectedInterfaceHash }
        }, [], ["--import", sidecar, .. hashes])
    };
    foreach (var (name, content, blockersOptions, extractOptions) in cases)
    {
        File.WriteAllText(manifest, JsonSerializer.Serialize(content));
        Run([.. cli, "blockers", app, "--manifest", manifest, "--output", report, .. blockersOptions]);
        JsonElement[] statuses = [.. JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(report))
            .GetProperty("entries").EnumerateArray()];
        for (int index = 0; index < methods.Length; index++)
        {
            var result = Execute([.. cli, "extract", app, $"ImportFixture.Application::{methods[index]}(ulong)",
                extracted, .. extractOptions]);
            string status = statuses[index].GetProperty("status").GetString()!;
            if ((result.Code == 0) != (status == "admitted"))
                throw new InvalidOperationException($"blockers ({name}) reports {methods[index]} {status}, " +
                    $"but extract exited {result.Code}:\n{result.Output}");
        }
        // The imported call is admitted only through its contract, so the pinned cases must admit it.
        if (name != "unpinned" && statuses[0].GetProperty("status").GetString() != "admitted")
            throw new InvalidOperationException($"blockers ({name}) did not admit the imported call:\n" +
                File.ReadAllText(report));
    }
    Console.WriteLine("PASS blockers admits exactly what extract accepts with contract imports");
}

partial class Program
{
    [GeneratedRegex(@"(?<before>,\s*)?\{ assembly := \{(?:[^{}]|\{[^{}]*\})*\}, " +
        @"parts := \[(?<parts>[^\]]*\], kind := )[^}]*\}(?=(?<after>,\s*)?)")]
    private static partial Regex PlatformDefinition { get; }
}
