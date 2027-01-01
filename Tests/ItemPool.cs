#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ExampleRejections.cs
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Diagnostics;
using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;

// An object pool with an intrusive free list: Rent reuses the free-list head, creates an item while
// under capacity, throws when every item is rented out, and faults on a null pool. Return takes a rented item back and
// refuses a null, foreign or idle one. Each mutation breaks one stated postcondition. The kernel checks the
// counterexample against the corresponding positive statement.
using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/ItemPool");
Directory.CreateDirectory(root);
const string Rent = "ItemPool::Rent()";
var proof = At("Examples/Proofs/PoolRent.lean");
string? cleanExtractionKey = null;
var checkedRent = verification.Verify(assembly, "Examples", Rent, proof, Path.Combine(root, "Rent"),
    onCleanExtractionCompiled: key => cleanExtractionKey = key);
Console.WriteLine("PASS Rent reuses the free-list head, creates under capacity, throws when exhausted or null");

// Return constructs two exceptions through overloads with different dependency slices and calls ThrowIfNull, so its
// caller carries the merged slices. The second proof changes their rows and links and requires refusal.
const string Return = "ItemPool::Return(Examples.PooledItem)";
verification.Verify(assembly, "Examples", Return, At("Examples/Proofs/PoolReturn.lean"), Path.Combine(root, "Return"));
Console.WriteLine("PASS Return relinks a rented item and runs the CoreLib constructor of each refusal");
verification.Verify(assembly, "Examples", Return, At("Tests/ItemPool/ReturnSlices.lean"),
    Path.Combine(root, "ReturnSlices"), theorem: "ReturnSlices.correctness");
Console.WriteLine("PASS Return's merged slices resolve both constructors and ThrowIfNull, and changed slices are refused");

// Rent's exhausted throw binds to CoreLib constructor rows after its three local methods. One set of shared
// templates must bind every row of both profiles' extractions, and must refuse the CoreLib head moved to another row.
string[] templateProfiles = ["scalar", "x64-v3"];
// Rent's three local methods and the six CoreLib rows of its exception's constructor.
const int BoundProgramLength = 9;
var shared = Path.Combine(root, "Templates");
var profiled = templateProfiles.Select(profile => Path.Combine(root, "Rent-" + profile)).ToArray();
for (var index = 0; index < templateProfiles.Length; index++)
    Run(Extract("extract", assembly, "Examples", Rent, profiled[index], templateProfiles[index]));
Run(["dotnet", ExtractorPath, "templates", shared, .. profiled]);
var sharedPath = shared + Path.PathSeparator + FixtureLeanPath();
CompileModule(shared, "Templates", sharedPath);
var restored = Directory.CreateTempSubdirectory("leancil-pool-template-");
try { CheckTemplateBindings(restored.FullName); }
finally { restored.Delete(recursive: true); }
CheckFailedBinding(File.ReadAllText(Path.Combine(profiled[0], "Extracted.lean")));
CheckLongCallerBindings();

var mutants = new List<Mutant>();
foreach (var mutation in new[] { "unmarked", "stale-link", "double-count", "repeated-id", "inverted-capacity" })
{
    var output = Path.Combine(root, "Mutated-" + mutation);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var pool = module.GetType("Examples.ItemPool");
        var item = module.GetType("Examples.PooledItem");
        var method = pool.Methods.Single(candidate => candidate.Name == "Rent");
        var code = method.Body.GetILProcessor();
        var instructions = method.Body.Instructions;
        switch (mutation)
        {
            case "unmarked":
                // item.IsRented = false
                var marking = instructions.Single(instruction => instruction.Operand is MethodReference called &&
                    called.Name == "set_IsRented");
                Require(marking.Previous, OpCodes.Ldc_I4_1).OpCode = OpCodes.Ldc_I4_0;
                break;
            case "stale-link":
                // item.NextFree = item.NextFree, so the rented item still links into the free list
                var next = item.Fields.Single(field => field.Name == "NextFree");
                var unlink = instructions.Single(instruction => instruction.OpCode == OpCodes.Ldnull);
                var receiver = unlink.Previous;
                if (receiver.OpCode.Code is not (Code.Ldloc_0 or Code.Ldloc_S or Code.Ldloc))
                    throw new InvalidOperationException("The null store does not follow a local load: " + receiver);
                code.InsertBefore(unlink, receiver.Operand is VariableDefinition local
                    ? Instruction.Create(receiver.OpCode, local)
                    : Instruction.Create(receiver.OpCode));
                code.Replace(unlink, Instruction.Create(OpCodes.Ldfld, next));
                break;
            case "double-count":
                // _freeCount -= 2
                var decrement = instructions.Single(instruction => instruction.OpCode == OpCodes.Sub);
                Require(decrement.Previous, OpCodes.Ldc_I4_1).OpCode = OpCodes.Ldc_I4_2;
                break;
            case "repeated-id":
                // _nextId += 0, so the next item created repeats this item's id
                var counter = instructions.Single(instruction => instruction.OpCode == OpCodes.Stfld &&
                    instruction.Operand is FieldReference field && field.Name == "_nextId");
                Require(Require(counter.Previous, OpCodes.Add).Previous, OpCodes.Ldc_I4_1).OpCode = OpCodes.Ldc_I4_0;
                break;
            case "inverted-capacity":
                // creates a new item exactly when every item the capacity allows is alive
                var capacity = instructions.Single(instruction => instruction.Operand is FieldReference field &&
                    field.Name == "_capacity");
                var test = capacity.Next;
                test.OpCode = test.OpCode.Code switch
                {
                    Code.Bne_Un_S => OpCodes.Beq_S,
                    Code.Bne_Un => OpCodes.Beq,
                    _ => throw new InvalidOperationException("The capacity test is not bne.un: " + test)
                };
                break;
        }
        module.Write(dll);
    }
    mutants.Add(new(mutation, dll, RentRefutation(mutation)));
}

// A null message could reach the exception's resource getter, so the site stays folded: the throw raises the
// folded exception and no CoreLib constructor joins the program's three local methods.
var unbound = Path.Combine(root, "Mutated-null-message");
Directory.CreateDirectory(unbound);
var unboundDll = Path.Combine(unbound, "Examples.dll");
int foldedPc;
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var instructions = module.GetType("Examples.ItemPool").Methods.Single(candidate => candidate.Name == "Rent")
        .Body.Instructions;
    var message = instructions.Single(instruction => instruction.OpCode == OpCodes.Ldstr);
    message.OpCode = OpCodes.Ldnull;
    message.Operand = null;
    var raised = message.Next.Next;
    if (raised.OpCode != OpCodes.Throw)
        throw new InvalidOperationException("The exhausted message does not reach a throw: " + raised);
    foldedPc = instructions.IndexOf(raised);
    module.Write(unboundDll);
}
var foldedProof = Path.Combine(unbound, "Folded.lean");
File.WriteAllText(foldedProof, $$"""
    import Extracted
    namespace ExampleProof
    /-- The throw raises the folded exception, and the program holds only the local methods. -/
    theorem correctness : Extracted.method0.code[{{foldedPc}}]? = some (.throw (some .invalidOperation)) ∧
        Extracted.program.length = 3 :=
      ⟨Extracted.method0_instruction{{foldedPc}}, by cil_kernel_rfl⟩
    #print axioms correctness
    end ExampleProof
    """);
verification.Verify(unboundDll, "Examples", Rent, foldedProof, unbound);
Console.WriteLine("PASS a null exception message keeps Rent's throw folded");

// IsIdle walks the free list through an object local; answering false on a match must break its contract.
const string IsIdle = "ItemPool::IsIdle(Examples.PooledItem)";
var idleProof = At("Examples/Proofs/PoolIdle.lean");
var unmatched = Path.Combine(root, "Mutated-unmatched");
Directory.CreateDirectory(unmatched);
var unmatchedDll = Path.Combine(unmatched, "Examples.dll");
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var method = module.GetType("Examples.ItemPool").Methods.Single(candidate => candidate.Name == "IsIdle");
    // return false where the walk meets the item
    method.Body.Instructions.Single(instruction => instruction.OpCode == OpCodes.Ldc_I4_1).OpCode = OpCodes.Ldc_I4_0;
    module.Write(unmatchedDll);
}
CheckExampleRefutations(["dotnet", ExtractorPath], Path.Combine(root, "Refutations"),
    new ContractCheck(Rent, assembly, proof, "ExampleProof.rent_holds", [.. mutants]),
    new ContractCheck(IsIdle, assembly, idleProof, "ExampleProof.correctness",
        [new("unmatched", unmatchedDll, IdleRefutation(idleProof))]));

string Contract(string file, string firstDefinition, string nextTheorem)
{
    var source = File.ReadAllText(file).ReplaceLineEndings("\n");
    var definition = source.IndexOf("\ndef " + firstDefinition + " ", StringComparison.Ordinal);
    var end = source.IndexOf("\ntheorem " + nextTheorem + " ", StringComparison.Ordinal);
    if (definition < 0 || end <= definition) throw new InvalidDataException("Missing contract in " + file);
    var start = source.LastIndexOf("\n\n", definition, StringComparison.Ordinal);
    var stop = source.LastIndexOf("\n\n", end, StringComparison.Ordinal);
    if (start < 0 || stop <= definition) throw new InvalidDataException("Cannot isolate the contract in " + file);
    return source[start..stop].Trim();
}

string PoolRefutation(string definitions, string witness) =>
    File.ReadAllText(At("Tests/ItemPool/Counterexample.lean.in"))
        .Replace("-- CONTRACT", definitions, StringComparison.Ordinal)
        .Replace("-- WITNESS", witness, StringComparison.Ordinal);

string RentRefutation(string mutation)
{
    var definitions = Contract(proof, "Links", "Links.formed");
    var witness = mutation switch
    {
        "unmarked" => """
            apply unexpected reuse_ready (fun result => PooledItem.IsRented.of result.1 firstItem) 1 0
            · rintro final item ⟨_, _, _, _, ⟨_, rented⟩⟩
              exact rented
            · decide
            · cil_kernel_rfl
            """,
        "stale-link" => """
            apply unexpected reuse_ready (fun result => PooledItem.NextFree.of result.1 firstItem)
              .null (.address secondItem)
            · rintro final item ⟨_, _, ⟨_, link⟩, _⟩
              exact link
            · decide
            · cil_kernel_rfl
            """,
        "double-count" => """
            apply unexpected reuse_ready (fun result => ItemPool._freeCount.of result.1 pool) 1 0
            · rintro final item ⟨_, _, _, ⟨_, count⟩, _⟩
              exact count
            · decide
            · cil_kernel_rfl
            """,
        "repeated-id" => """
            apply unexpected create_ready (fun result => ItemPool._nextId.of result.1 pool) 1 0
            · rintro final item ⟨_, ⟨_, nextId⟩, _⟩
              exact nextId
            · decide
            · cil_kernel_rfl
            """,
        "inverted-capacity" => """
            exact MethodContract.Refuted.of_fault (observed := 256)
              (fault := ⟨0, 12, .thrown .invalidOperation⟩) create_ready (by decide) (by cil_kernel_rfl)
            """,
        _ => throw new ArgumentOutOfRangeException(nameof(mutation))
    };
    // Two edits affect a second execution path in addition to the counterexample in the batch.
    var otherPath = mutation switch
    {
        "unmarked" => """
            /-- Creation also returns an item whose rented flag is still zero. -/
            private theorem unmarked_creation : rentContract.Refuted Extracted.program 0 := by
              apply unexpected create_ready (fun result => match result.2 with
                | [.object (.address item)] => some (PooledItem.IsRented.of result.1 item)
                | _ => none) (some 1) (some 0)
              · rintro final item ⟨_, _, _, _, _, _, ⟨_, rented⟩⟩
                exact congrArg some rented
              · decide
              · cil_kernel_rfl
            #print axioms unmarked_creation
            """,
        "inverted-capacity" => """
            /-- With both issued items rented out, the changed comparison permits another rental. -/
            private theorem returns_when_full :
                let full := initial true false
                full.WellFormed ∧ ItemPool._free.of full pool = .null ∧
                ItemPool._live.of full pool = ItemPool._capacity.of full pool ∧
                (invoke Extracted.program 256 0 [.object (.address pool)] full).map
                  (fun result => result.2 matches [.object (.address _)]) = .ok true := by
              exact ⟨initial_formed true false, rfl, rfl, by cil_kernel_rfl⟩
            #print axioms returns_when_full
            """,
        _ => ""
    };
    var example = File.ReadAllText(At("Tests/ItemPool/RefuteRent.lean.in"));
    return PoolRefutation(definitions, example.Replace("-- MUTANT",
        witness.ReplaceLineEndings("\n  "), StringComparison.Ordinal) + "\n" + otherPath);
}

string IdleRefutation(string file) =>
    PoolRefutation(Contract(file, "listed", "idle_holds"), File.ReadAllText(At("Tests/ItemPool/RefuteIdle.lean.in")));

void CheckTemplateBindings(string restoredDirectory)
{
    var paths = profiled.Select(directory => directory + Path.PathSeparator + sharedPath).ToArray();
    for (var index = 0; index < profiled.Length; index++)
    {
        if (index == 0 && RestoreScalarRent(profiled[index], restoredDirectory))
            paths[index] = restoredDirectory + Path.PathSeparator + sharedPath;
        else
            CompileModule(profiled[index], "Extracted", paths[index]);
        var binding = "TemplateBindings" + index;
        var bindings = File.ReadAllText(Path.Combine(shared, binding + ".lean"));
        if (TemplateTheorem.Count(bindings) != BoundProgramLength)
            throw new InvalidOperationException($"Expected a binding for each of Rent's {BoundProgramLength} methods");
        if (index == 0)
        {
            const int firstRuntime = 3;
            bindings += "\nopen Extracted\n";
            for (var method = firstRuntime; method < BoundProgramLength; method++)
                bindings += $"example : constructorImage.rowMethod? localMethods profile environment " +
                    $"{method - firstRuntime} = some method{method} := method{method}_decoder_eq\n";
            bindings += """
                example : True := by
                  fail_if_success
                    have wrong : constructorImage.rowMethod? localMethods profile environment 1 = some method3 :=
                      CIL.Runtime.Net11WinX64.ConstructorImage.rowMethod?_of_validated runtimeRows_eq
                        runtime_validated (by cil_kernel_rfl)
                  trivial
                """;
        }
        File.WriteAllText(Path.Combine(profiled[index], binding + ".lean"), bindings);
        CompileModule(profiled[index], binding, paths[index]);
    }
    // Rent's callees are its two local helpers, then the first CoreLib row.
    var movedHead = File.ReadAllLines(Path.Combine(shared, "TemplateBindings0.lean"));
    var rentBinding = Array.FindIndex(movedHead, line =>
        line.Contains("theorem method0_template :", StringComparison.Ordinal));
    const string RentCallees = "Extracted.environment 1 2 3)";
    if (rentBinding < 0 || !movedHead[rentBinding + 1].Contains(RentCallees, StringComparison.Ordinal))
        throw new InvalidOperationException("Rent's template binding does not name callees 1, 2 and 3");
    movedHead[rentBinding + 1] = movedHead[rentBinding + 1].Replace(RentCallees, "Extracted.environment 1 2 4)",
        StringComparison.Ordinal);
    File.WriteAllLines(Path.Combine(profiled[0], "MovedHead.lean"), movedHead);
    var movedRefusal = "";
    try { CompileModule(profiled[0], "MovedHead", paths[0]); }
    catch (InvalidOperationException error) when (error.Message.Contains("error:"))
    {
        movedRefusal = error.Message;
    }
    RequireFailureIn([.. movedHead.Select(line => line.Replace("@[cil_code] ", "", StringComparison.Ordinal))],
        ["method0_template"], "moved-head", movedRefusal);
    Console.WriteLine(
        "PASS shared templates bind Rent's local and CoreLib rows in two profiles and refuse a moved row");
}

// Lean must report the constructor that does not match the caller and end. The declarations after the failed binding
// refer to names it did not define, and a raised heartbeat limit lets Lean work on one of them for minutes.
void CheckFailedBinding(string extraction)
{
    const string matching = "[(.invalidOperation, [Extraction.messageParameter])]";
    const string other = "[(.argumentOutOfRange, [Extraction.messageParameter, Extraction.messageParameter])]";
    if (extraction.Split(matching).Length != 2)
        throw new InvalidDataException("Rent's extraction does not name its exception's constructor once");
    var directory = Directory.CreateDirectory(Path.Combine(root, "OtherConstructor")).FullName;
    var file = Path.Combine(directory, "Extracted.lean");
    File.WriteAllText(file, extraction.Replace(matching, other, StringComparison.Ordinal));
    var start = new ProcessStartInfo(verification.LeanExecutable, ["--root=" + directory, file])
    {
        RedirectStandardOutput = true
    };
    start.Environment["LEAN_PATH"] = FixtureLeanPath();
    using var lean = Process.Start(start)!;
    var output = lean.StandardOutput.ReadToEndAsync();
    var limit = TimeSpan.FromMinutes(3);
    if (!lean.WaitForExit(limit))
    {
        lean.Kill(entireProcessTree: true);
        throw new InvalidOperationException($"Lean did not end within {limit} of a failed constructor binding");
    }
    var firstError = output.Result.Split('\n')
        .FirstOrDefault(line => line.Contains(": error", StringComparison.Ordinal));
    if (lean.ExitCode == 0 || firstError is null ||
        !firstError.Contains("constructorImage.bindCaller?", StringComparison.Ordinal) ||
        !firstError.Contains("evaluates to none", StringComparison.Ordinal))
        throw new InvalidOperationException("The first error does not name the failed binding: " + firstError);
    Console.WriteLine("PASS another exception's constructor fails at Rent's binding and ends the check");
}

// A binding needs more heartbeats the longer its caller is: 509 instructions with one throw exceed the default limit.
// A tenth of that limit on the rest of the file stands for a longer caller, so each binding must carry its own.
void CheckLongCallerBindings()
{
    const string recursionDepth = "set_option maxRecDepth 65536\n";
    var directory = Directory.CreateDirectory(Path.Combine(root, "LongCallers")).FullName;
    string Caller(string name, int rounds, int throws) => $"public static ulong {name}(ulong x) {{ " +
        string.Concat(Enumerable.Range(1, rounds).Select(round => $"x = (x * {2 * round + 1}UL) ^ (x + {round}UL); ")) +
        string.Concat(Enumerable.Range(0, throws).Select(value =>
            $"if (x == {value}UL) throw new System.InvalidOperationException(\"value {value}\"); ")) + "return x; }\n";
    File.WriteAllText(Path.Combine(directory, "LongCallers.cs"),
        "public static class LongCallers {\n" + Caller("One", 25, 1) + Caller("Two", 100, 2) + "}\n");
    File.WriteAllText(Path.Combine(directory, "LongCallers.csproj"), """
        <Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net11.0</TargetFramework>
        <Optimize>true</Optimize></PropertyGroup></Project>
        """);
    Run(["dotnet", "build", Path.Combine(directory, "LongCallers.csproj"), "-c", "Release"]);
    // A caller's only call is bound with its whole program, and several throws are bound in their caller's evidence.
    foreach (var (name, next) in new[] { ("One", "def assemblies :="), ("Two", "theorem method0Original_eq ") })
    {
        var output = Path.Combine(directory, name);
        Run(Extract("extract", Path.Combine(directory, "bin", "LongCallers.dll"), "LongCallers",
            $"LongCallers::{name}(ulong)", output));
        var extraction = File.ReadAllText(Path.Combine(output, "Extracted.lean")).ReplaceLineEndings("\n");
        if (extraction.Split(recursionDepth).Length != 2 || extraction.Split("\n" + next).Length != 2)
            throw new InvalidDataException($"{name}'s extraction does not hold one binding");
        var bound = extraction[..(extraction.IndexOf("\n" + next, StringComparison.Ordinal) + 1)]
            .Replace(recursionDepth, recursionDepth + "set_option maxHeartbeats 20000\n", StringComparison.Ordinal);
        var file = Path.Combine(output, "Binding.lean");
        File.WriteAllText(file, bound + "end Extracted\n");
        var lean = Execute([verification.LeanExecutable, "--root=" + output, file],
            environment: new Dictionary<string, string> { ["LEAN_PATH"] = FixtureLeanPath() });
        if (lean.Code != 0)
            throw new InvalidOperationException($"{name}'s binding has no heartbeat limit of its own:\n" + lean.Output);
    }
    Console.WriteLine("PASS bindings of long callers keep their own heartbeat limit");
}

// The template extractor runs independently. Its manifest and source must match the scalar proof's,
// and the authenticated module must come from the same certified library and support modules.
bool RestoreScalarRent(string directory, string restoredDirectory)
{
    if (cleanExtractionKey is null || !verification.UseSuccessCache) return false;
    var extraction = ExtractionIdentity.Read(directory);
    var sourceHash = Sha(Path.Combine(directory, "Extracted.lean"));
    if (extraction.Sha256 != checkedRent.identitySha256 || sourceHash != extraction.GeneratedSha256) return false;
    var fixture = fixtureVerification!;
    var environment = fixture.StandaloneEnvironmentKey(fixture.libraryKey!, fixture.SessionModules(FixturePackage()));
    var key = StandaloneExtractionKey(environment, "\n" + sourceHash);
    return key == cleanExtractionKey && verification.RestoreSuccess(key, restoredDirectory);
}

void CompileModule(string directory, string module, string leanPath)
{
    var output = Run(["lean", "--root=" + directory, "-o", Path.Combine(directory, module + ".olean"),
        Path.Combine(directory, module + ".lean")], leanPath: leanPath, progress: "Checking " + module);
    if (output.Contains("sorryAx", StringComparison.Ordinal))
        throw new InvalidOperationException("Admitted declaration in " + module);
}

Instruction Require(Instruction instruction, OpCode expected) => instruction.OpCode == expected
    ? instruction
    : throw new InvalidOperationException($"Expected {expected} before the mutated store, found {instruction}");

// The deliberately mismatched template must fail at its binding equation.
void RequireFailureIn(string[] source, string[] theorems, string mutation, string refusal)
{
    var ranges = theorems.Select(theorem => TheoremLines(source, theorem)).ToArray();
    var lines = ItemPoolError.Matches(refusal).Select(match => int.Parse(match.Groups[1].Value))
        .ToArray();
    bool Inside(int line, (int Start, int End) range) => line > range.Start && line <= range.End + 1;
    var stray = lines.Length == 0 || lines.Any(line => !ranges.Any(range => Inside(line, range)));
    if (stray || ranges.Any(range => !lines.Any(line => Inside(line, range))))
        throw new InvalidOperationException(
            $"The {mutation} mutation did not fail exactly inside {string.Join(", ", theorems)}:\n{refusal}");
}

(int Start, int End) TheoremLines(string[] lines, string theorem)
{
    var start = Array.FindIndex(lines, line => line.StartsWith($"theorem {theorem} ", StringComparison.Ordinal));
    var end = Array.FindIndex(lines, line => line == $"#print axioms {theorem}");
    return start < 0 || end < start
        ? throw new InvalidDataException("The pool proofs do not state " + theorem)
        : (start, end);
}

partial class Program
{
    [GeneratedRegex(@"theorem method\d+_template :")]
    private static partial Regex TemplateTheorem { get; }

    [GeneratedRegex(@"\.lean:(\d+):\d+: error")]
    private static partial Regex ItemPoolError { get; }
}
