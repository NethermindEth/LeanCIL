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
#:include GeneratedEvidence.cs
#:include RejectedEvidence.cs
#:include TailCallFixtures.cs

using System.Text;
using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;

var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/ConstrainedCalls");
Directory.CreateDirectory(root);
var evidence = new GeneratedEvidence(root);
var rejected = new RejectedEvidence(root);
RequireLeanFixtures("CIL.Extraction.Translation", "CIL.SymbolicExecution", "Tests.ConstrainedEvidence",
    "Tests.ConstantCalls");

// Keep the exact emitted definitions and constrained obligations; unrelated certificates
// are covered by the complete positive extraction, not recomputed for each mutation.
static string Narrowed(string source, out string control)
{
    var obligations = ConstrainedObligation.Matches(source);
    var methodCount = DefinedMethods(source).Length;
    if (methodCount == 0 || obligations.Count != methodCount)
        throw new Exception("Unexpected constrained obligation count");
    var declarations = GeneratedTheorem.Replace(source, "");
    declarations = AxiomsCommand.Replace(declarations, "");
    declarations = ResolutionFactsCommand.Replace(declarations, "");
    var names = obligations.Select(match => match.Groups["name"].Value).ToArray();
    var narrowed = declarations.Replace("end Extracted", string.Join("\n", obligations.Zip(names).Select(pair =>
        pair.First.Value + "\n#print axioms " + pair.Second)) + "\nend Extracted", StringComparison.Ordinal);
    control = CheckedEvidenceControl(source, narrowed, names, 0);
    return narrowed;
}

var directAssembly = Path.Combine(root, "direct-generic.dll");
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var method = module.GetType("Examples.ConstrainedCalls").Methods.Single(method => method.Name == "DirectGeneric");
    var call = method.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Call);
    var target = (MethodReference)call.Operand;
    method.Body.GetILProcessor().InsertBefore(call, Instruction.Create(OpCodes.Constrained, target.DeclaringType));
    call.OpCode = OpCodes.Callvirt;
    module.Write(directAssembly);
}

foreach (var (name, type, expected) in new[]
{
    ("Implicit", "CounterValue", 42),
    ("Explicit", "ExplicitCounterValue", 43),
    ("Mutating", "CounterValue", 43),
    ("MutatingExplicit", "ExplicitCounterValue", 44),
    ("Generic", "GenericCounterValue`1<System.Int32>", 42),
    ("GenericExplicit", "ExplicitGenericCounterValue`1<System.Int32>", 44),
    ("DirectGeneric", "GenericCounterValue`1<System.Int32>", 42),
    ("ClosedBoth", "ClosedInterfaceCounter", 85),
    ("ClosedGeneric", "GenericInterfaceCounter`1<System.Int32>", 42)
})
{
    var output = Path.Combine(root, name);
    Run(["dotnet", ExtractorPath, "extract", name == "DirectGeneric" ? directAssembly : assembly,
        $"ConstrainedCalls::{name}(Examples.{type}&)", output]);
    var source = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
    // A specialized body's field operands carry no token, so its closed raw method names the field by the row the
    // definition's token names.
    if (name == "Generic" && !source.Split('\n').Any(line =>
            line.Contains("Closed : Extraction.RawMethod", StringComparison.Ordinal) &&
            line.Contains("name!\"Value\"", StringComparison.Ordinal)))
        throw new InvalidOperationException($"The closed body of {name} does not name its field operand Value");
    var proof = Path.Combine(root, name + ".lean");
    var extent = type.Contains('`') ? 8 : 4;
    File.WriteAllText(proof, source + $$"""

        private def inputMemory : CIL.Safety.Memory := {
          allocations := fun identity => if identity == 0 then
            some ⟨.callerStack, ⟨{{extent}}, 1, []⟩, true, []⟩ else none
          cells := fun _ offset => ⟨if offset == 0 then 42 else 0, true⟩
          views := [⟨0, 0, {{extent}}, true, true⟩]
          nextIdentity := 1 }
        theorem constrained_result :
            (CIL.Safety.invoke Extracted.program 32 0 [.reference (.address ⟨0, 0⟩)]
              inputMemory).map Prod.snd = .ok [.scalar (.i32 {{expected}})] := by cil_kernel_rfl
        #print axioms constrained_result
        """);

    var calls = DirectLinks(source, name == "DirectGeneric" ? 1 : 2);
    if (calls.Length != 1) throw new Exception("Missing constrained call mutation target");
    var forged = Path.Combine(root, name + "-wrong-target.lean");
    var narrowed = Narrowed(source, out var control);
    File.AppendAllText(proof, "\n" + control);
    evidence.Add(proof, "PASS compiled constrained call, certificate and obligation eligibility: " + name);
    if (!type.Contains('`') && !name.StartsWith("Closed", StringComparison.Ordinal))
    {
        // The link names another method than the one the constraint resolves.
        File.WriteAllText(forged, ForgeLink(narrowed, calls[0].Method, calls[0].Pc, ".direct 0"));
        rejected.Add(forged, "PASS forged constrained target: " + name, "ConstrainedCallsValid");
    }
    if (type.Contains('`'))
    {
        const string arguments = "ownerArguments := [.primitive .int32]";
        if (!narrowed.Contains(arguments, StringComparison.Ordinal))
            throw new Exception("Missing generic dispatch owner mutation target");
        var wrongOwner = Path.Combine(root, name + "-wrong-owner.lean");
        File.WriteAllText(wrongOwner, narrowed.Replace(arguments,
            "ownerArguments := [.primitive .int64]", StringComparison.Ordinal));
        rejected.Add(wrongOwner, "PASS forged constrained owner specialization: " + name, "ConstrainedCallsValid");
    }
    if (name == "ClosedBoth")
    {
        var forgedOwner = Path.Combine(root, name + "-wrong-interface.lean");
        var overrides = Int32Override.Match(narrowed);
        if (!overrides.Success) throw new Exception("Missing closed interface override mutation target");
        File.WriteAllText(forgedOwner, narrowed.Replace(overrides.Value,
            overrides.Value.Replace(".primitive .int32", ".primitive .int64", StringComparison.Ordinal),
            StringComparison.Ordinal));
        rejected.Add(forgedOwner, "PASS wrong closed interface override with identical signature",
            "ConstrainedCallsValid");
    }
}

var twoOwners = Path.Combine(root, "TwoGenericOwners");
Run(["dotnet", ExtractorPath, "extract", assembly,
    "ConstrainedCalls::TwoGenericOwners(Examples.GenericCounterValue`1<System.Int32>&," +
    "Examples.GenericCounterValue`1<System.Int64>&)", twoOwners]);
var twoOwnerProof = Path.Combine(root, "TwoGenericOwners.lean");
File.WriteAllText(twoOwnerProof, File.ReadAllText(Path.Combine(twoOwners, "Extracted.lean")) + """

    private def twoOwnerMemory : CIL.Safety.Memory := {
      allocations := fun identity => if identity == 0 then
        some ⟨.callerStack, ⟨24, 1, []⟩, true, []⟩ else none
      cells := fun _ offset => ⟨if offset == 0 || offset == 8 then 42 else 0, true⟩
      views := [⟨0, 0, 24, true, true⟩]
      nextIdentity := 1 }
    theorem distinct_owner_results :
        (CIL.Safety.invoke Extracted.program 64 0
          [.reference (.address ⟨0, 0⟩), .reference (.address ⟨0, 8⟩)]
          twoOwnerMemory).map Prod.snd = .ok [.scalar (.i32 84)] := by rfl
    #print axioms distinct_owner_results
    """);
evidence.Add(twoOwnerProof, "PASS distinct constrained owner specializations");

// `in` interface members and their explicit implementations carry modreq(InAttribute) on the reference.
// Words at 0, 8 and 16 hold 40, 1 and 1: Add yields 41 and Sum 42 only when every operand is read.
const string inAttribute = " modreq(System.Runtime.InteropServices.InAttribute)";
const string inMemory = """

    private def inMemory : CIL.Safety.Memory := {
      allocations := fun identity => if identity == 0 then
        some ⟨.callerStack, ⟨24, 8, []⟩, true, []⟩ else none
      cells := fun _ offset => ⟨if offset == 0 then 40 else if offset == 8 || offset == 16 then 1 else 0, true⟩
      views := [⟨0, 0, 24, true, true⟩]
      nextIdentity := 1 }
    """;
foreach (var (name, selector, claim) in new[]
{
    ("InExplicitAdd", "Examples.InWord::Examples.IInWord<Examples.InWord>.Add(Examples.InWord&" + inAttribute +
        ",Examples.InWord&)", """
        theorem in_result : ((CIL.Safety.invoke Extracted.program 32 0
            [.reference (.address ⟨0, 0⟩), .reference (.address ⟨0, 8⟩), .reference (.address ⟨0, 16⟩)]
            inMemory).map fun result => ((result.1.cells 0 16).bits, result.2)) = .ok (41, []) := rfl
        """),
    ("InExplicitSum", "Examples.InWord::Examples.IInWord<Examples.InWord>.Sum(System.ReadOnlySpan<ulong>&" +
        inAttribute + ")", """
        theorem in_result : (CIL.Safety.invoke Extracted.program 32 0
            [.reference (.address ⟨0, 0⟩), .bufferSpan ⟨.address ⟨0, 8⟩, 2, 8, false⟩]
            inMemory).map Prod.snd = .ok [.scalar (.i64 42)] := rfl
        """),
    // The specialized helper forwards its readonly span reference through the constrained slot.
    ("InConstrainedSum", "InParameters::ConstrainedSum(Examples.InWord&,System.ReadOnlySpan<ulong>)", """
        theorem in_result : (CIL.Safety.invoke Extracted.program 32 0
            [.reference (.address ⟨0, 0⟩), .bufferSpan ⟨.address ⟨0, 8⟩, 2, 8, false⟩]
            inMemory).map Prod.snd = .ok [.scalar (.i64 42)] := by cil_kernel_rfl
        """),
    ("InConstrained", "InParameters::Constrained(Examples.InWord&,Examples.InWord&)", """
        theorem in_result : (CIL.Safety.invoke Extracted.program 32 0
            [.reference (.address ⟨0, 0⟩), .reference (.address ⟨0, 8⟩)]
            inMemory).map Prod.snd = .ok [.scalar (.i64 41)] := by cil_kernel_rfl
        """)
})
{
    var output = Path.Combine(root, name);
    Run(["dotnet", ExtractorPath, "extract", assembly, selector, output]);
    var proof = Path.Combine(root, name + ".lean");
    File.WriteAllText(proof, File.ReadAllText(Path.Combine(output, "Extracted.lean")) + inMemory + "\n" + claim +
        "#print axioms in_result\n");
    evidence.Add(proof, "PASS in-modifier reference parameter: " + name);
}

// Static interface slots dispatch through the closed operation and flag structs, as the runtime does.
var staticInterfaces = System.Reflection.Assembly.Load(File.ReadAllBytes(assembly))
    .GetType("Examples.StaticInterfaces")!;
foreach (var name in new[] { "AddCounted", "XorPlain" })
{
    var output = Path.Combine(root, "Static-" + name);
    Run(["dotnet", ExtractorPath, "extract", assembly, $"StaticInterfaces::{name}(ulong,ulong)", output]);
    var claims = new[] { (0UL, 0UL), (5UL, 7UL), (ulong.MaxValue, 1UL), (1UL << 63, ulong.MaxValue) }
        .Select(input => (input,
            result: (ulong)staticInterfaces.GetMethod(name)!.Invoke(null, [input.Item1, input.Item2])!))
        .Select(pair => $"(CIL.Safety.invoke Extracted.program 32 0 [.scalar (.i64 {pair.input.Item1}), " +
            $".scalar (.i64 {pair.input.Item2})] CIL.Safety.Memory.empty).map Prod.snd = " +
            $".ok [.scalar (.i64 {pair.result})]").ToArray();
    var proof = Path.Combine(root, "Static-" + name + ".lean");
    File.WriteAllText(proof, File.ReadAllText(Path.Combine(output, "Extracted.lean")) +
        "\ntheorem static_result :\n    " + string.Join(" ∧\n    ", claims) +
        " :=\n  ⟨" + string.Join(", ", claims.Select(_ => "rfl")) + "⟩\n#print axioms static_result\n");
    evidence.Add(proof, "PASS static interface dispatch: " + name);
}

// Generic-math conversions closed over integer primitives truncate and extend as the runtime does.
var genericMath = System.Reflection.Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.GenericMath")!;
foreach (var name in new[] { "NarrowByte", "NarrowChar", "NarrowSignedByte", "WidenSigned", "WidenUnsigned" })
{
    var output = Path.Combine(root, "GenericMath-" + name);
    Run(["dotnet", ExtractorPath, "extract", assembly, $"GenericMath::{name}(ulong)", output]);
    var claims = new[] { 0UL, 0x7FUL, 0x80UL, 0x1_2345_8000UL, 0xFFFF_FFFF_8000_00FFUL, ulong.MaxValue }
        .Select(input => (input, result: (ulong)genericMath.GetMethod(name)!.Invoke(null, [input])!))
        .Select(pair => $"(CIL.Safety.invoke Extracted.program 32 0 [.scalar (.i64 {pair.input})] " +
            $"CIL.Safety.Memory.empty).map Prod.snd = .ok [.scalar (.i64 {pair.result})]").ToArray();
    var proof = Path.Combine(root, "GenericMath-" + name + ".lean");
    File.WriteAllText(proof, File.ReadAllText(Path.Combine(output, "Extracted.lean")) +
        "\ntheorem conversion_result :\n    " + string.Join(" ∧\n    ", claims) +
        " :=\n  ⟨" + string.Join(", ", claims.Select(_ => "rfl")) + "⟩\n#print axioms conversion_result\n");
    evidence.Add(proof, "PASS generic-math conversion: " + name);
}

static void CheckPruning(string proof, bool expected)
{
    var pruned = expected ? "true" : "false";
    File.AppendAllText(proof, $$"""

        /-- Whether the extracted program contains a hole under this profile. -/
        theorem flag_pruning :
            (Extracted.program.any fun method =>
              method.code.any fun op => op matches .unadmitted _) = {{pruned}} := by decide +kernel
        #print axioms flag_pruning

        """);
}

// A flag getter whose body is a constant return prunes the block it guards, so the process clock read
// there is never extracted; results match the runtime, which runs neither read for these flags.
var constantFlags = staticInterfaces.Assembly.GetType("Examples.ConstantFlags")!;
foreach (var name in new[] { "TraceOff", "CountOn" })
{
    var output = Path.Combine(root, "Flags-" + name);
    Run(["dotnet", ExtractorPath, "extract", assembly, $"ConstantFlags::{name}(ulong)", output]);
    var source = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
    var claims = new[] { 0UL, 5UL, ulong.MaxValue, 1UL << 63 }
        .Select(input => (input, result: (ulong)constantFlags.GetMethod(name)!.Invoke(null, [input])!))
        .Select(pair => $"(CIL.Safety.invoke Extracted.program 32 0 [.scalar (.i64 {pair.input})] " +
            $"CIL.Safety.Memory.empty).map Prod.snd = .ok [.scalar (.i64 {pair.result})]").ToArray();
    var proof = Path.Combine(root, "Flags-" + name + ".lean");
    File.WriteAllText(proof, source + "\ntheorem flag_result :\n    " + string.Join(" ∧\n    ", claims) +
        " := by\n  repeat' apply And.intro\n  all_goals cil_kernel_rfl\n#print axioms flag_result\n");
    CheckPruning(proof, true);
    evidence.Add(proof, "PASS constant flag pruning: " + name);
}

// A getter computed from other getters folds through their certificates: conjunction, negation, a chain of
// getters, generic type tests, derived-interface bodies and a gate taking an argument each prune the clock read
// they guard. Static slots on closed generic struct receivers run the receiver's closed implementation or the
// default body of the interface instantiated at its type arguments; a flag there folds like any other.
string? widthNarrow = null;
foreach (var (type, name, pruned, assume) in new (string, string, bool?, bool)[]
{
    ("ComputedFlags", "TraceBoth", true, false), ("ComputedFlags", "TraceNotOff", true, false),
    ("ComputedFlags", "TraceChained", true, false), ("ComputedFlags", "TraceGated", true, false),
    ("ComputedFlags", "TraceSilent", true, false), ("ComputedFlags", "TraceArgument", true, false),
    // A gate whose word depends on its argument is not a constant, so neither of its blocks is pruned.
    ("ComputedFlags", "CountSplit", false, false),
    // A getter reading a static field is never constant, so neither of its blocks is pruned.
    ("ComputedFlags", "CountConfigured", false, true),
    ("GenericReceivers", "TraceNarrow", true, false), ("GenericReceivers", "CountWide", null, false),
    ("GenericReceivers", "WidthNarrow", null, false), ("GenericReceivers", "WidthWide", null, false),
    ("GenericReceivers", "PadNarrow", null, false), ("GenericReceivers", "PadWide", null, false)
})
{
    var output = Path.Combine(root, type + "-" + name);
    Run(["dotnet", ExtractorPath, "extract", assembly, $"{type}::{name}(ulong)", output,
        .. assume ? new[] { "--assume-initialized", "Examples.StaticScalars" } : []]);
    var source = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
    if (name == "WidthNarrow") widthNarrow = source;
    var entry = staticInterfaces.Assembly.GetType("Examples." + type)!.GetMethod(name)!;
    var claims = new[] { 0UL, 5UL, ulong.MaxValue, 1UL << 63 }
        .Select(input => (input, result: (ulong)entry.Invoke(null, [input])!))
        .Select(pair => $"(CIL.Safety.invoke Extracted.program 64 0 [.scalar (.i64 {pair.input})] " +
            $"CIL.Safety.Memory.empty).map Prod.snd = .ok [.scalar (.i64 {pair.result})]").ToArray();
    var proof = Path.Combine(root, type + "-" + name + ".lean");
    File.WriteAllText(proof, source + "\ntheorem flag_result :\n    " + string.Join(" ∧\n    ", claims) +
        " := by\n  repeat' apply And.intro\n  all_goals cil_kernel_rfl\n#print axioms flag_result\n");
    if (pruned is bool expected) CheckPruning(proof, expected);
    evidence.Add(proof, $"PASS {type}: {name}");
}

// The receiver's catalog lists the interface instantiated at its own type argument; listing another
// instantiation leaves the slot unimplemented.
const string narrowWidth = "interfaces := [.apply (.objectConstructor \"Examples, Version=1.0.0.0, Culture=neutral, " +
    "PublicKeyToken=null\" \"Examples.IWidth\\u00601\") (.primitive .uint32)";
if (widthNarrow?.Contains(narrowWidth, StringComparison.Ordinal) != true)
    throw new Exception("Missing generic receiver interface mutation target");
var wrongInstance = Path.Combine(root, "WidthNarrow-wrong-instance.lean");
File.WriteAllText(wrongInstance, Narrowed(widthNarrow, out _).Replace(narrowWidth,
    narrowWidth.Replace(".primitive .uint32", ".primitive .uint64"), StringComparison.Ordinal));
rejected.Add(wrongInstance, "PASS forged generic receiver interface instantiation", "ConstrainedCallsValid");

// A recursive pair of getters never folds; extraction terminates and rejects the recursion.
var recursive = Execute(["dotnet", ExtractorPath, "extract", assembly, "ComputedFlags::CountPing(ulong)",
    Path.Combine(root, "Reject-computed-recursion")]);
if (recursive.Code == 0 || !recursive.Output.Contains("Recursive managed dependency", StringComparison.Ordinal))
    throw new Exception("Incorrect recursive flag rejection\n" + recursive.Output);
Console.WriteLine("PASS recursive flag rejection");

// The caller's certificate is rechecked against the called getter's: pointing the call at the other
// getter or claiming the other word fails the caller's feature flow, and changing the getter's loaded
// word or claiming the getter returns 1 fails the getter's own.
var flagsOutput = Path.Combine(root, "Flags-TraceThenCount");
Run(["dotnet", ExtractorPath, "extract", assembly, "ConstantFlags::TraceThenCount(ulong)", flagsOutput]);
var flags = File.ReadAllText(Path.Combine(flagsOutput, "Extracted.lean"));
var offCaller = OffCallerSignature.Match(flags);
var offGetter = OffGetterSignature.Match(flags);
var onGetter = OnGetterSignature.Match(flags);
if (!offCaller.Success || !offGetter.Success || !onGetter.Success)
    throw new Exception("Missing constant flag mutation targets");
var (callerIndex, offIndex, onIndex) =
    (offCaller.Groups[1].Value, offGetter.Groups[1].Value, onGetter.Groups[1].Value);
var offMethod = int.Parse(offIndex, System.Globalization.CultureInfo.InvariantCulture);
flags = SeparateClosedBody(flags, offMethod);
var offCalls = DirectLinks(flags, offMethod)
    .Where(call => call.Method.ToString(System.Globalization.CultureInfo.InvariantCulture) == callerIndex).ToArray();
string FlagDefinition(string name) => FlagDefinitionLine.Matches(flags)
    .FirstOrDefault(match => match.Groups["name"].Value == name)?.Value ?? "";
var callerStates = FlagDefinition($"method{callerIndex}FeatureStates");
var offBody = FlagDefinition($"method{offIndex}Closed");
var offStates = FlagDefinition($"method{offIndex}FeatureStates");
const string offWord = "stack := [some (BitVec.ofInt 32 (0))]";
const string onWord = "stack := [some (BitVec.ofInt 32 (1))]";
const string offLoad = "{ offset := 0, opcode := 22, operand := .none }";
var firstWord = callerStates.IndexOf(offWord, StringComparison.Ordinal);
if (offCalls.Length != 1 || firstWord < 0 || !offBody.Contains(offLoad, StringComparison.Ordinal) ||
    !offStates.Contains(offWord, StringComparison.Ordinal))
    throw new Exception("Missing constant flag mutation sites");
var forgedStates = callerStates[..firstWord] + onWord + callerStates[(firstWord + offWord.Length)..];
foreach (var (mutation, forgedSource, obligation) in new[]
{
    ("swapped-callee", ForgeLink(flags, offCalls[0].Method, offCalls[0].Pc, $".direct {onIndex}"), callerIndex),
    ("forged-word", flags.Replace(callerStates, forgedStates, StringComparison.Ordinal), callerIndex),
    ("callee-word", flags.Replace(offBody, offBody.Replace(offLoad,
        "{ offset := 0, opcode := 21, operand := .none }", StringComparison.Ordinal), StringComparison.Ordinal),
        offIndex),
    ("callee-certificate", flags.Replace(offStates, offStates.Replace(offWord, onWord, StringComparison.Ordinal),
        StringComparison.Ordinal), offIndex)
})
{
    var forged = Path.Combine(root, "Flags-" + mutation + ".lean");
    File.WriteAllText(forged, forgedSource);
    rejected.Add(forged, "PASS forged constant flag: " + mutation,
        "Extraction.FeatureFlowValid", FeatureObligation(obligation));
}

// Extraction keeps the guarded block, and so rejects its clock read, whenever the flag is live or the
// getter's certificate shows no single word, even for a getter that still evaluates to false. A getter
// computing false from tracked words prunes the block like a constant return.
const string clockRejection = "Contract imports from framework assemblies are not supported";
foreach (var (mutation, selector) in new[]
{
    ("live-flag", "TraceOn"), ("swapped-flag", "TraceOff"), ("untracked-flag", "TraceOff"),
    ("computed-flag", "TraceOff")
})
{
    var dll = assembly;
    if (mutation != "live-flag")
    {
        dll = Path.Combine(root, "flags-" + mutation + ".dll");
        using var module = ModuleDefinition.ReadModule(assembly);
        var getter = module.GetType("Examples.StepOff").Methods.Single(method => method.Name == "get_IsActive");
        var body = getter.Body.GetILProcessor();
        var load = getter.Body.Instructions[0];
        if (mutation == "swapped-flag") load.OpCode = OpCodes.Ldc_I4_1;
        // Feature flow tracks no conversion, so the narrowed false is unknown.
        else if (mutation == "untracked-flag") body.InsertAfter(load, Instruction.Create(OpCodes.Conv_U1));
        else
        {
            body.InsertAfter(load, Instruction.Create(OpCodes.Ldc_I4_0));
            body.InsertAfter(load.Next, Instruction.Create(OpCodes.Or));
        }
        module.Write(dll);
    }
    var output = Path.Combine(root, "Reject-flags-" + mutation);
    var result = Execute(["dotnet", ExtractorPath, "extract", dll, $"ConstantFlags::{selector}(ulong)", output]);
    if (mutation == "computed-flag")
    {
        if (result.Code != 0)
            throw new Exception("Computed constant flag was not pruned\n" + result.Output);
        evidence.Add(Path.Combine(output, "Extracted.lean"), "PASS computed constant flag pruning");
        continue;
    }
    if (result.Code == 0 || !result.Output.Contains(clockRejection, StringComparison.Ordinal))
        throw new Exception("Incorrect live constant flag rejection: " + mutation + "\n" + result.Output);
    Console.WriteLine("PASS live constant flag rejection: " + mutation);
}

// A generic static virtual slot runs the interface default for a struct without an override, the override
// otherwise, and a derived interface's re-implementation over the default; the balance left behind (less the
// price, twice it or the price less one) tells them apart.
var examples = System.Reflection.Assembly.Load(File.ReadAllBytes(assembly));
var defaultNarrowed = new Dictionary<string, string>();
foreach (var (name, type) in new[]
    {
        ("SpendDefault", "Allowance"), ("SpendOverride", "DoublingAllowance"),
        ("SpendRefunding", "RefundingAllowance")
    })
{
    var output = Path.Combine(root, "Static-" + name);
    Run(["dotnet", ExtractorPath, "extract", assembly, $"StaticVirtualDefaults::{name}(Examples.{type}&)", output]);
    var source = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
    var receiverType = examples.GetType("Examples." + type)!;
    var left = receiverType.GetField("Left")!;
    var memories = new StringBuilder();
    var claims = new[] { 42UL, 6UL, 5UL, 0UL }.Select(balance =>
    {
        var receiver = Activator.CreateInstance(receiverType)!;
        left.SetValue(receiver, balance);
        object[] arguments = [receiver];
        var result = (ulong)examples.GetType("Examples.StaticVirtualDefaults")!.GetMethod(name)!
            .Invoke(null, arguments)!;
        memories.Append($$"""

            private def memory{{balance}} : CIL.Safety.Memory := {
              allocations := fun identity => if identity == 0 then
                some ⟨.callerStack, ⟨8, 8, []⟩, true, []⟩ else none
              cells := fun _ offset => ⟨if offset == 0 then {{balance}} else 0, true⟩
              views := [⟨0, 0, 8, true, true⟩]
              nextIdentity := 1 }
            """);
        return $"((CIL.Safety.invoke Extracted.program 32 0 [.reference (.address ⟨0, 0⟩)] memory{balance}).map " +
            $"fun result => ((result.1.cells 0 0).bits, result.2)) = " +
            $".ok ({left.GetValue(arguments[0])}, [.scalar (.i64 {result})])";
    }).ToArray();
    var proof = Path.Combine(root, "Static-" + name + ".lean");
    File.WriteAllText(proof, source + memories + "\n\ntheorem default_result :\n    " +
        string.Join(" ∧\n    ", claims) + " :=\n  ⟨" + string.Join(", ", claims.Select(_ => "rfl")) + "⟩\n" +
        "#print axioms default_result\n");
    defaultNarrowed[name] = Narrowed(source, out var control);
    File.AppendAllText(proof, "\n" + control);
    evidence.Add(proof, "PASS static virtual default dispatch: " + name);
}

// The emitted call must name the resolved instance: another method, a hidden override or a changed
// method type argument each leave the caller's constrained obligation unprovable.
var (spendDefault, spendOverride) = (defaultNarrowed["SpendDefault"], defaultNarrowed["SpendOverride"]);
Match SpendSite(string source, string allowance) => ConstrainedLayoutPattern.SpendSite.Matches(source)
    .FirstOrDefault(match => match.Groups["owner"].Value == allowance) ?? Match.Empty;
var defaultSite = SpendSite(spendDefault, "Examples.Allowance");
var overrideSite = SpendSite(spendOverride, "Examples.DoublingAllowance");
var hiddenOverride = ConstrainedLayoutPattern.Override.Matches(spendOverride)
    .FirstOrDefault(match => overrideSite.Success && match.Groups["token"].Value == overrideSite.Groups["token"].Value)
    ?? Match.Empty;
var defaultBody = ConstrainedLayoutPattern.DefaultBody.Match(spendDefault);
var defaultCalls = defaultBody.Success
    ? DirectLinks(spendDefault,
        int.Parse(defaultBody.Groups[1].Value, System.Globalization.CultureInfo.InvariantCulture))
    : [];
if (!defaultSite.Success || !hiddenOverride.Success || !defaultBody.Success || defaultCalls.Length != 1)
    throw new Exception("Missing static virtual default mutation target");
foreach (var (mutation, forgedSource) in new[]
{
    ("wrong-target", ForgeLink(spendDefault, defaultCalls[0].Method, defaultCalls[0].Pc, ".direct 0")),
    ("hidden-override", spendOverride.Replace(hiddenOverride.Value, "overrides := []", StringComparison.Ordinal)),
    ("method-argument", spendDefault.Replace(defaultSite.Value, defaultSite.Value.Replace(
        $"{defaultSite.Groups["price"].Value}, ", $"{defaultSite.Groups["argument"].Value}, ",
        StringComparison.Ordinal),
        StringComparison.Ordinal))
})
{
    var forged = Path.Combine(root, "Static-default-" + mutation + ".lean");
    File.WriteAllText(forged, forgedSource);
    rejected.Add(forged, "PASS forged static virtual default dispatch: " + mutation, "ConstrainedCallsValid");
}

// Each receiver runs its most specific interface-level body, as the runtime does: IScaleMore's over the
// default, the deeper IScaleMost's, the struct's own over both, and IMeasureFive's for a base abstract slot.
// A derived getter's word decides the flag: Loud keeps its block and Quiet prunes the clock read.
var mostSpecificSources = new Dictionary<string, string>();
foreach (var (owner, name) in new[]
{
    ("MostSpecificBodies", "More"), ("MostSpecificBodies", "Most"), ("MostSpecificBodies", "Own"),
    ("MostSpecificBodies", "Five"), ("DerivedFlags", "CountLoud"), ("DerivedFlags", "TraceQuiet")
})
{
    var output = Path.Combine(root, "MostSpecific-" + name);
    Run(["dotnet", ExtractorPath, "extract", assembly, $"{owner}::{name}(ulong)", output]);
    var source = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
    mostSpecificSources[name] = source;
    var method = examples.GetType("Examples." + owner)!.GetMethod(name)!;
    var claims = new[] { 0UL, 5UL, ulong.MaxValue, 1UL << 63 }
        .Select(input => (input, result: (ulong)method.Invoke(null, [input])!))
        .Select(pair => $"(CIL.Safety.invoke Extracted.program 32 0 [.scalar (.i64 {pair.input})] " +
            $"CIL.Safety.Memory.empty).map Prod.snd = .ok [.scalar (.i64 {pair.result})]").ToArray();
    var proof = Path.Combine(root, "MostSpecific-" + name + ".lean");
    File.WriteAllText(proof, source + "\ntheorem most_specific_result :\n    " + string.Join(" ∧\n    ", claims) +
        " :=\n  ⟨" + string.Join(", ", claims.Select(_ => "rfl")) + "⟩\n#print axioms most_specific_result\n");
    if (name == "TraceQuiet") CheckPruning(proof, true);
    evidence.Add(proof, "PASS most specific interface body: " + name);
}

// Hiding IScaleMost's MethodImpl from the catalog makes Lean select IScaleMore's body, so the emitted call no
// longer matches; moving the entry outside its pin's scope leaves it unreadable for dispatch.
static string InEntry(string source, string identity, string from, string to)
{
    var entry = source.IndexOf($"\"{identity}\" .interfaceType, valueType :=", StringComparison.Ordinal);
    var at = entry < 0 ? -1 : source.IndexOf(from, entry, StringComparison.Ordinal);
    if (at < 0) throw new Exception("Missing dispatch catalog mutation target: " + identity + " " + from);
    return source[..at] + to + source[(at + from.Length)..];
}
var most = mostSpecificSources["Most"];
var mostEntry = most.IndexOf("\"Examples.IScaleMost\" .interfaceType, valueType :=", StringComparison.Ordinal);
var mostOverride = DispatchOverride.Match(most[mostEntry..]);
var examplesPin = AssemblyPin.Match(most);
if (!mostOverride.Success || !examplesPin.Success) throw new Exception("Missing most specific mutation targets");
foreach (var (mutation, forgedSource) in new[]
{
    ("hidden-override", InEntry(most, "Examples.IScaleMost", mostOverride.Value, "overrides := []")),
    ("unpinned-interface", InEntry(most, "Examples.IScaleMost", examplesPin.Value,
        "assembly := ⟨{ name := name!\"Other\", version := ⟨1, 0, 0, 0⟩, culture := name!\"\", " +
        "publicKeyToken := none }⟩"))
})
{
    var forged = Path.Combine(root, "MostSpecific-" + mutation + ".lean");
    File.WriteAllText(forged, forgedSource);
    rejected.Add(forged, "PASS forged most specific dispatch: " + mutation, "ConstrainedCallsValid");
}

AddTailCallFixtures(assembly, root, evidence, rejected);
evidence.Check();
rejected.Check();

// A static slot needs `call` and a unique static implementation on the receiver.
foreach (var (mutation, marker) in new[]
{
    ("static-callvirt", "Unsupported constrained method slot"),
    ("static-implementation", "has no unique struct implementation")
})
{
    var dll = Path.Combine(root, mutation + ".dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var step = module.GetType("Examples.StaticInterfaces").Methods.Single(method => method.Name == "Step");
        var flag = step.Body.Instructions.First(instruction => instruction.OpCode.Code == Code.Constrained).Next;
        if (mutation == "static-callvirt") flag.OpCode = OpCodes.Callvirt;
        else
        {
            // Roslyn records even an implicit static implementation as an explicit override.
            var getter = module.GetType("Examples.StepOn").Methods.Single(method => method.Name == "get_IsActive");
            getter.Overrides.Clear();
            getter.Name = "get_Inactive";
        }
        module.Write(dll);
    }
    var staticRejection = Execute(["dotnet", ExtractorPath, "extract", dll,
        "StaticInterfaces::AddCounted(ulong,ulong)", Path.Combine(root, "Reject-" + mutation)]);
    if (staticRejection.Code == 0 || !staticRejection.Output.Contains(marker, StringComparison.Ordinal))
        throw new Exception("Incorrect static constrained rejection: " + mutation + "\n" + staticRejection.Output);
    Console.WriteLine("PASS static constrained extraction rejection: " + mutation);
}

// The fixture separates the bodies only if the runtime runs the derived re-implementation (price less one).
var refunding = examples.GetType("Examples.RefundingAllowance")!;
var refundingReceiver = Activator.CreateInstance(refunding)!;
refunding.GetField("Left")!.SetValue(refundingReceiver, 42UL);
object[] refundingArguments = [refundingReceiver];
examples.GetType("Examples.StaticVirtualDefaults")!.GetMethod("SpendRefunding")!.Invoke(null, refundingArguments);
if ((ulong)refunding.GetField("Left")!.GetValue(refundingArguments[0])! != 40)
    throw new Exception("Derived interface re-implementation did not run");

// An abstract generic slot has no fallback, and an unrecorded same-signature struct method beside a
// default body is ambiguous: neither may resolve to the interface body.
// A receiver interface from another assembly cannot be checked for a re-implementation, so it fails closed.
foreach (var (mutation, marker) in new[]
{
    ("abstract-generic-slot", "has no unique struct implementation"),
    ("unrecorded-implementation", "has no unique struct implementation"),
    ("external-interface", "requires every interface of the receiver")
})
{
    var dll = Path.Combine(root, mutation + ".dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var slot = module.GetType("Examples.IAllowance`1").Methods
            .Single(method => method.Name == "Spend" && method.HasGenericParameters);
        if (mutation == "abstract-generic-slot")
        {
            slot.Body = null;
            slot.Attributes |= MethodAttributes.Abstract;
        }
        else if (mutation == "external-interface")
            module.GetType("Examples.Allowance").Interfaces.Add(
                new InterfaceImplementation(module.ImportReference(typeof(IDisposable))));
        else
        {
            var receiver = module.GetType("Examples.Allowance");
            var unrecorded = new MethodDefinition("Spend", MethodAttributes.Public | MethodAttributes.Static |
                MethodAttributes.HideBySig, slot.ReturnType);
            unrecorded.GenericParameters.Add(new GenericParameter("TPrice", unrecorded));
            unrecorded.Parameters.Add(new ParameterDefinition(new ByReferenceType(receiver)));
            unrecorded.Body.GetILProcessor().Append(Instruction.Create(OpCodes.Ldc_I4_0));
            unrecorded.Body.GetILProcessor().Append(Instruction.Create(OpCodes.Ret));
            receiver.Methods.Add(unrecorded);
        }
        module.Write(dll);
    }
    var defaultRejection = Execute(["dotnet", ExtractorPath, "extract", dll,
        "StaticVirtualDefaults::SpendDefault(Examples.Allowance&)", Path.Combine(root, "Reject-" + mutation)]);
    if (defaultRejection.Code == 0 ||
        !defaultRejection.Output.Contains(marker, StringComparison.Ordinal))
        throw new Exception("Incorrect static default rejection: " + mutation + "\n" + defaultRejection.Output);
    Console.WriteLine("PASS static default extraction rejection: " + mutation);
}

// Two unrelated overriding interfaces leave no most specific body, a re-abstracting most specific
// MethodImpl leaves none at all, and an unlisted inherited interface could hide a more specific one.
// A derived getter's word, not the base default's, decides the flag: making Quiet's true keeps the clock.
foreach (var (mutation, selector, marker) in new[]
{
    ("diamond", "MostSpecificBodies::More(ulong)", "has no unique most specific interface implementation"),
    ("reabstraction", "MostSpecificBodies::Most(ulong)", "re-abstracts it"),
    ("unlisted-base", "MostSpecificBodies::Most(ulong)", "requires every interface of the receiver"),
    ("derived-flag-live", "DerivedFlags::TraceQuiet(ulong)", clockRejection)
})
{
    var dll = Path.Combine(root, "most-specific-" + mutation + ".dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        MethodDefinition Body(string type) => module.GetType("Examples." + type).Methods.Single(method =>
            method.Overrides.Count == 1);
        if (mutation == "diamond")
            module.GetType("Examples.ScaleMore").Interfaces.Add(
                new InterfaceImplementation(module.GetType("Examples.IScaleSide")));
        else if (mutation == "reabstraction")
        {
            var body = Body("IScaleMost");
            body.Body = null;
            body.Attributes |= MethodAttributes.Abstract | MethodAttributes.Virtual;
        }
        else if (mutation == "unlisted-base")
        {
            var receiver = module.GetType("Examples.ScaleMost");
            receiver.Interfaces.Remove(receiver.Interfaces.Single(implementation =>
                implementation.InterfaceType.Name == "IScaleMore"));
        }
        else Body("IQuiet").Body.Instructions[0].OpCode = OpCodes.Ldc_I4_1;
        module.Write(dll);
    }
    var result = Execute(["dotnet", ExtractorPath, "extract", dll, selector,
        Path.Combine(root, "Reject-most-specific-" + mutation)]);
    if (result.Code == 0 || !result.Output.Contains(marker, StringComparison.Ordinal))
        throw new Exception("Incorrect most specific rejection: " + mutation + "\n" + result.Output);
    Console.WriteLine("PASS most specific extraction rejection: " + mutation);
}

foreach (var (mutation, marker) in new[]
{
    ("prefix", "adjacent concrete constrained receiver"),
    ("branch", "Branch enters the instruction after a prefix"),
    ("constraint", "Unsupported generic method constraints")
})
{
    var dll = Path.Combine(root, mutation + ".dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var method = module.GetType("Examples.ConstrainedCalls").Methods.Single(method => method.Name == "Read");
        var prefix = method.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Constrained);
        if (mutation == "prefix") { prefix.OpCode = OpCodes.Nop; prefix.Operand = null; }
        else if (mutation == "branch")
            method.Body.GetILProcessor().InsertBefore(prefix, Instruction.Create(OpCodes.Br, prefix.Next));
        else module.GetType("Examples.CounterValue").Interfaces.Clear();
        module.Write(dll);
    }
    var extractionRejection = Execute(["dotnet", ExtractorPath, "extract", dll,
        "ConstrainedCalls::Implicit(Examples.CounterValue&)", Path.Combine(root, "Reject-" + mutation)]);
    if (extractionRejection.Code == 0 || !extractionRejection.Output.Contains(marker, StringComparison.Ordinal))
        throw new Exception("Incorrect constrained rejection: " + mutation + "\n" + extractionRejection.Output);
    Console.WriteLine("PASS constrained extraction rejection: " + mutation);
}

// A receiver still open after specialization names no implementation to run, so specialization rejects it.
var openDll = Path.Combine(root, "open-receiver.dll");
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var flag = module.GetType("Examples.WordFlag`1");
    var trace = module.GetType("Examples.GenericReceivers").Methods.Single(method => method.Name == "Trace");
    var open = new GenericInstanceType(flag);
    open.GenericArguments.Add(flag.GenericParameters[0]);
    trace.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Constrained).Operand = open;
    module.Write(openDll);
}
var openRejection = Execute(["dotnet", ExtractorPath, "extract", openDll, "GenericReceivers::TraceNarrow(ulong)",
    Path.Combine(root, "Reject-open-receiver")]);
const string openMarker = "Foreign generic parameter owner in specialized body";
if (openRejection.Code == 0 || !openRejection.Output.Contains(openMarker, StringComparison.Ordinal))
    throw new Exception("Incorrect open generic receiver rejection" + Environment.NewLine + openRejection.Output);
Console.WriteLine("PASS constrained extraction rejection: open-generic-receiver");

// Only System.Runtime's modreq(InAttribute) directly on a by-reference parameter is admitted.
const string modifierRejection = "except System.Runtime's modreq(InAttribute) directly on a by-reference parameter";
MethodDefinition InAdd(ModuleDefinition module) => module.GetType("Examples.InWord").Methods
    .Single(method => method.Name.EndsWith(".Add", StringComparison.Ordinal));
foreach (var mutation in new[]
    { "modopt", "other-modreq", "by-value", "nested", "versioned-scope", "foreign-scope", "flattened-name" })
{
    var dll = Path.Combine(root, "in-" + mutation + ".dll");
    string selector;
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var method = InAdd(module);
        var modified = (RequiredModifierType)method.Parameters[0].ParameterType;
        var reference = (ByReferenceType)modified.ElementType;
        var runtime = (AssemblyNameReference)modified.ModifierType.Scope;
        TypeReference Forged(AssemblyNameReference scope)
        {
            module.AssemblyReferences.Add(scope);
            return new(modified.ModifierType.Namespace, modified.ModifierType.Name, module, scope);
        }
        method.Parameters[0].ParameterType = mutation switch
        {
            "flattened-name" => new RequiredModifierType(new TypeReference("",
                "System.Runtime.InteropServices.InAttribute", module, runtime), reference),
            "modopt" => new OptionalModifierType(modified.ModifierType, reference),
            "other-modreq" => new RequiredModifierType(
                new TypeReference("System.Runtime.CompilerServices", "IsVolatile", module, runtime), reference),
            "by-value" => new RequiredModifierType(modified.ModifierType, reference.ElementType),
            "nested" => new ByReferenceType(new RequiredModifierType(modified.ModifierType, reference.ElementType)),
            "versioned-scope" => new RequiredModifierType(Forged(new AssemblyNameReference(runtime.Name,
                new Version(12, 0, 0, 0)) { PublicKeyToken = runtime.PublicKeyToken }), reference),
            _ => new RequiredModifierType(Forged(new AssemblyNameReference("Forged", runtime.Version)), reference)
        };
        selector = method.FullName;
        module.Write(dll);
    }
    var result = Execute(["dotnet", ExtractorPath, "extract", dll, selector,
        Path.Combine(root, "Reject-in-" + mutation)]);
    if (result.Code == 0 || !result.Output.Contains(modifierRejection, StringComparison.Ordinal))
        throw new Exception("Incorrect in-modifier rejection: " + mutation + "\n" + result.Output);
    Console.WriteLine("PASS in-modifier rejection: " + mutation);
}

// A slot reference without the modifier names a different signature, so it cannot reach the `in` member.
var plainSlot = Path.Combine(root, "in-plain-slot.dll");
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var call = (MethodReference)module.GetType("Examples.InParameters").Methods.Single(method => method.Name == "Add")
        .Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Callvirt).Operand;
    call.Parameters[0].ParameterType = ((RequiredModifierType)call.Parameters[0].ParameterType).ElementType;
    module.Write(plainSlot);
}
var plainSlotResult = Execute(["dotnet", ExtractorPath, "extract", plainSlot,
    "InParameters::Constrained(Examples.InWord&,Examples.InWord&)", Path.Combine(root, "Reject-in-plain-slot")]);
if (plainSlotResult.Code == 0 ||
    !plainSlotResult.Output.Contains("Unsupported constrained method slot", StringComparison.Ordinal))
    throw new Exception("Incorrect plain slot rejection\n" + plainSlotResult.Output);
Console.WriteLine("PASS in-modifier rejection: plain slot reference");

// Signatures differing only in the modifier are rejected: the certificate erases it.
var twin = Path.Combine(root, "in-twin.dll");
string inSelector, plainSelector;
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var method = InAdd(module);
    var copy = new MethodDefinition(method.Name, MethodAttributes.Private | MethodAttributes.HideBySig,
        method.ReturnType);
    var plain = ((RequiredModifierType)method.Parameters[0].ParameterType).ElementType;
    copy.Parameters.Add(new ParameterDefinition(plain));
    copy.Parameters.Add(new ParameterDefinition(method.Parameters[1].ParameterType));
    foreach (var instruction in method.Body.Instructions)
    {
        var cloned = Instruction.Create(OpCodes.Nop);
        cloned.OpCode = instruction.OpCode;
        cloned.Operand = instruction.Operand;
        copy.Body.Instructions.Add(cloned);
    }
    if (method.Body.Instructions.Any(instruction =>
        instruction.Operand is Instruction or Instruction[] or ParameterDefinition))
        throw new Exception("In-modifier twin requires a straight-line body with short argument loads");
    method.DeclaringType.Methods.Add(copy);
    (inSelector, plainSelector) = (method.FullName, copy.FullName);
    module.Write(twin);
}
foreach (var (selector, index) in new[] { (inSelector, 0), (plainSelector, 1) })
{
    var result = Execute(["dotnet", ExtractorPath, "extract", twin, selector,
        Path.Combine(root, "in-twin-" + index)]);
    if (result.Code == 0 || !result.Output.Contains("Ambiguous modifier-only twin", StringComparison.Ordinal) ||
        !result.Output.Contains("cannot distinguish modifier-only overloads", StringComparison.Ordinal))
        throw new Exception("Incorrect in-modifier twin rejection: " + selector + "\n" + result.Output);
}
Console.WriteLine("PASS in-modifier rejection: modifier-only twins");

static partial class ConstrainedLayoutPattern
{
    const string Price = """(?<price>\.aggregate \("[^"]+" \+\+ "Examples\.TriplePrice"\) \d+)""";
    const string Argument = """(?<argument>\.aggregate \("[^"]+" \+\+ "(?<owner>[^"]+)"\) \d+)""";

    const string Target = """target := \.managed (?<token>\d+), typeArguments := """;

    [GeneratedRegex($"""{Target}\[{Price}, {Argument}\], ownerArgumentCount := 1""")]
    internal static partial Regex SpendSite { get; }

    [GeneratedRegex("""overrides := \[\((?<token>\d+), [^\]\r\n]+?DoublingAllowance"\) \d+\)\)\]""")]
    internal static partial Regex Override { get; }

    const string Definition = """def method(\d+)Original : Extraction\.RawMethod := """;

    [GeneratedRegex($$"""{{Definition}}\{ token := \d+, owner := "[^"]+::Examples\.IAllowance\\u00601["]""")]
    internal static partial Regex DefaultBody { get; }
}

partial class Program
{
    [GeneratedRegex(@"(?m)^theorem (?<name>method\d+_constrained_validated) : [^\r\n]+\r?$")]
    private static partial Regex ConstrainedObligation { get; }

    [GeneratedRegex(@"overrides := \[\(\d+, \.apply \([^\r\n]+?\.primitive \.int32\)\)\]")]
    private static partial Regex Int32Override { get; }

    const string FlagSignature = @"(?m)^def method(\d+)Signature : String := ""[^""]+";

    [GeneratedRegex(FlagSignature + @"Trace\\u003CExamples\.StepOff")]
    private static partial Regex OffCallerSignature { get; }

    [GeneratedRegex(FlagSignature + "StepOff::get_IsActive")]
    private static partial Regex OffGetterSignature { get; }

    [GeneratedRegex(FlagSignature + "StepOn::get_IsActive")]
    private static partial Regex OnGetterSignature { get; }

    [GeneratedRegex(@"(?m)^def (?<name>method\d+(?:Closed|FeatureStates)) : [^\r\n]+")]
    private static partial Regex FlagDefinitionLine { get; }

    [GeneratedRegex(@"overrides := \[\(\d+, [^\]]+\]")]
    private static partial Regex DispatchOverride { get; }

    [GeneratedRegex(@"assembly := assembly\d+")]
    private static partial Regex AssemblyPin { get; }
}
