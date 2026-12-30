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
#:include MethodDefinitions.cs
#:include RejectedEvidence.cs

using System.Reflection;
using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;

// Instance members of closed generic classes and closed generic structs, extracted as entries and callees.
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/GenericClasses");
Directory.CreateDirectory(root);
RequireLeanFixtures("CIL.Extraction.Translation", "CIL.SymbolicExecution");
var evidence = new GeneratedEvidence(root);
var rejected = new RejectedEvidence(root);
var runtime = Assembly.Load(File.ReadAllBytes(assembly));
const ulong input = 5;

Type Mode(string name) => runtime.GetType("Examples." + name) ?? throw new InvalidOperationException(name);
ulong Clr(string mode, string member, Type? methodArgument = null)
{
    var receiver = Activator.CreateInstance(runtime.GetType("Examples.Scaler`1")!.MakeGenericType(Mode(mode)))!;
    var method = receiver.GetType().GetMethod(member)!;
    if (methodArgument is not null) method = method.MakeGenericMethod(methodArgument);
    return (ulong)method.Invoke(receiver, [input])!;
}

string Extract(string name, string selector, string dll, params string[] typeArguments)
{
    var output = Path.Combine(root, name);
    Run(["dotnet", ExtractorPath, "extract", dll, selector, output,
        .. typeArguments.SelectMany(argument => new[] { "--type-argument", argument })]);
    return File.ReadAllText(Path.Combine(output, "Extracted.lean"));
}

// The receiver an entry's closed body states, which the caller's instance records as its runtime type.
string Receiver(string source) =>
    ClosedReceiver.Match(source).Groups[1] is { Success: true } found
        ? found.Value : throw new InvalidOperationException("Closed receiver class missing");

string ReceiverTheorem(string source, string receiver, string result) => $$"""

    /-- A caller's live, fieldless instance of the closed class at identity 0. -/
    def receiverMemory : CIL.Safety.Memory :=
      CIL.Safety.objectMemory CIL.Safety.Memory.empty ⟨{{Receiver(source)}}, []⟩ 0

    /-- The closed instance member returns the CLR's result through its receiver. -/
    theorem generic_receiver_result :
        (CIL.Safety.invoke Extracted.program 64 0 [.object {{receiver}}, .scalar (.i64 {{input}})]
          receiverMemory).map Prod.snd = {{result}} := by cil_kernel_rfl
    #print axioms generic_receiver_result
    """;

// Each closed instantiation folds its own type test and calls the other member through `call` on `this`.
var cases = new (string Name, string Selector, string[] Arguments, ulong Expected)[]
{
    ("TwiceWide", "Examples.Scaler`1::ScaleTwice(ulong)", ["WideMode"], Clr("WideMode", "ScaleTwice")),
    ("TwiceNarrow", "Examples.Scaler`1::ScaleTwice(ulong)", ["NarrowMode"], Clr("NarrowMode", "ScaleTwice")),
    // A generic instance member takes its own arguments before the owner's.
    ("MatchOther", "Examples.Scaler`1::Match(ulong)", ["NarrowMode", "WideMode"],
        Clr("WideMode", "Match", Mode("NarrowMode"))),
    ("MatchSame", "Examples.Scaler`1::Match(ulong)", ["WideMode", "WideMode"],
        Clr("WideMode", "Match", Mode("WideMode")))
};
var sources = new Dictionary<string, string>();
foreach (var (name, selector, arguments, expected) in cases)
{
    var source = sources[name] =
        Extract(name, selector, assembly, [.. arguments.Select(Mode).Select(type => type.FullName!)]);
    var path = Path.Combine(root, name + ".lean");
    File.WriteAllText(path, source + ReceiverTheorem(source, "(.address ⟨0, 0⟩)",
        $".ok [.scalar (.i64 {expected})]"));
    evidence.Add(path, $"PASS closed generic class member: {name} = {expected}");
}

// `callvirt` checks the receiver for null before entering the closed member; `call` does not.
var callvirtDll = Path.Combine(root, "Callvirt.dll");
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var twice = module.GetType("Examples.Scaler`1").Methods.Single(method => method.Name == "ScaleTwice");
    foreach (var instruction in twice.Body.Instructions.Where(instruction => instruction.OpCode.Code == Code.Call))
        instruction.OpCode = OpCodes.Callvirt;
    module.Write(callvirtDll);
}
foreach (var (name, dll, receiver, result) in new[]
{
    ("CallvirtLive", callvirtDll, "(.address ⟨0, 0⟩)", $".ok [.scalar (.i64 {Clr("WideMode", "ScaleTwice")})]"),
    ("CallvirtNull", callvirtDll, ".null", ".error ⟨0, 3, .thrown .nullReference⟩"),
    ("CallNull", assembly, ".null", $".ok [.scalar (.i64 {Clr("WideMode", "ScaleTwice")})]")
})
{
    var source = Extract(name, "Examples.Scaler`1::ScaleTwice(ulong)", dll, "Examples.WideMode");
    if (dll == callvirtDll && !source.Contains("opcode := 111", StringComparison.Ordinal))
        throw new InvalidOperationException("Rewritten member has no callvirt: " + name);
    var path = Path.Combine(root, name + ".lean");
    File.WriteAllText(path, source + ReceiverTheorem(source, receiver, result));
    evidence.Add(path, "PASS closed generic class receiver check: " + name);
}

// An instance member of a closed generic struct is itself an entry; its receiver is the caller's address.
{
    var source = Extract("PairSecond", "Examples.GenericPair`1::GetSecond()", assembly, "System.UInt64");
    var path = Path.Combine(root, "PairSecond.lean");
    File.WriteAllText(path, source + """

        /-- Caller storage whose byte at offset `i` is `i`, holding one `GenericPair<ulong>`. -/
        def pairMemory : CIL.Safety.Memory :=
          { allocations := fun identity => if identity == 0 then
              some ⟨.callerStack, ⟨16, 8, []⟩, true, [16]⟩ else none
            cells := fun _ offset => ⟨BitVec.ofNat 8 offset, true⟩
            views := [⟨0, 0, 16, true, true⟩], nextIdentity := 1 }

        /-- The entry `GenericPair<ulong>.GetSecond` reads the second word through its receiver. -/
        theorem generic_struct_entry :
            (CIL.Safety.invoke Extracted.program 64 0 [.reference (.address ⟨0, 0⟩)] pairMemory).map
              Prod.snd = .ok [.scalar (.i64 0x0F0E0D0C0B0A0908)] := by cil_kernel_rfl
        #print axioms generic_struct_entry
        """);
    evidence.Add(path, "PASS closed generic struct entry: GenericPair<ulong>.GetSecond");
}

string ChangeDefinition(string source, string name, string before, string after)
{
    var match = UniqueDefinition(source, name);
    if (!match.Value.Contains(before, StringComparison.Ordinal))
        throw new InvalidOperationException($"Missing mutation target in {name}: {before}");
    return source[..match.Index] + match.Value.Replace(before, after, StringComparison.Ordinal) +
        source[(match.Index + match.Length)..];
}

// The open receiver is the class applied to its own parameter, which metadata binding checks.
const string bodyRefused = "the decoded method does not match its body bytes or metadata";
var twiceWide = sources["TwiceWide"];
var open = OpenReceiver.Match(twiceWide);
if (!open.Success) throw new InvalidOperationException("Open receiver class missing");
var openReceiver = $".apply (.objectConstructor {open.Groups["class"].Value})";
var receiverCases = new (string Name, string After)[]
{
    // A generic class member must name its class's arguments, not the class alone.
    ("flat", $".object {open.Groups["class"].Value}"),
    ("method-parameter", openReceiver + " (.parameter 1)"),
    ("absent", "none")
};
foreach (var (name, after) in receiverCases)
{
    var body = SeparateClosedBody(NarrowEvidence(twiceWide, "method0_body_validated"), 0);
    var before = $"receiverClass := some ({openReceiver} (.parameter 0))";
    var path = Path.Combine(root, "receiver-" + name + ".lean");
    File.WriteAllText(path, ChangeDefinition(body, "method0Original", before,
        "receiverClass := " + (after == "none" ? after : $"some ({after})")));
    rejected.Add(path, "PASS rejected open generic receiver: " + name, bodyRefused);
}

// The closed receiver is the open receiver at the instantiation's arguments.
{
    var narrowed = SeparateClosedBody(NarrowEvidence(twiceWide, "method0_specialization_validated"), 0);
    var path = Path.Combine(root, "closed-receiver.lean");
    File.WriteAllText(path, ChangeDefinition(narrowed, "method0Closed",
        "Examples.WideMode\" 0)), objectFieldCount", "Examples.NarrowMode\" 0)), objectFieldCount"));
    rejected.Add(path, "PASS rejected closed generic receiver at another argument", "Extraction.instantiateMethod");
}

// A member's receiver must name the class a call site's owner names.
{
    var narrowed = NarrowEvidence(twiceWide, "method0_calls_validated");
    var path = Path.Combine(root, "callee-receiver.lean");
    File.WriteAllText(path, ChangeDefinition(SeparateClosedBody(narrowed, 1), "method1Closed",
        "Examples.WideMode\" 0)), objectFieldCount", "Examples.NarrowMode\" 0)), objectFieldCount"));
    rejected.Add(path, "PASS rejected callee with another closed receiver", "ManagedCallsValid");
}

foreach (var (name, selector, arguments, expected) in new (string, string, string[], string)[]
{
    ("field", "Examples.Tally`1::Read()", ["WideMode"], "Unsupported field of a generic class instance"),
    ("construction", "Examples.GenericClassConstruction::Construct(ulong)", [],
        "Unsupported construction of a generic class"),
    ("virtual", "Examples.Shaped`1::Size(ulong)", ["WideMode"], "Unsupported virtual method of a generic class"),
    ("opaque receiver", "Examples.ScalerHolder::Through(Examples.ScalerHolder,ulong)", [],
        "Unsupported receiver loaded from a field"),
    ("parameter", "Examples.ScalerHolder::Pass(Examples.Scaler`1<Examples.WideMode>,ulong)", [],
        "Unsupported type: Examples.Scaler`1<Examples.WideMode>"),
    ("unclosed entry", "Examples.Scaler`1::Scale(ulong)", [], "followed by 1 for Examples.Scaler`1")
})
{
    var run = Execute(["dotnet", ExtractorPath, "extract", assembly, selector, Path.Combine(root, "Rejected"),
        .. arguments.SelectMany(argument => new[] { "--type-argument", "Examples." + argument })]);
    if (run.Code == 0 || !run.Output.Contains(expected, StringComparison.Ordinal))
        throw new InvalidOperationException($"Expected rejection of {name}: {expected}\n{run.Output}");
    Console.WriteLine("PASS rejected generic class " + name);
}
evidence.Check();
rejected.Check();

partial class Program
{
    [GeneratedRegex(@"(?m)^def method0Closed : Extraction\.RawMethod := \{.*?receiverClass := some \((.*?)\), " +
        "objectFieldCount")]
    private static partial Regex ClosedReceiver { get; }

    [GeneratedRegex(@"receiverClass := some \(\.apply \(\.objectConstructor (?<class>""[^""]*"" " +
        @"""Examples\.Scaler\\u00601"")\) \(\.parameter 0\)\)")]
    private static partial Regex OpenReceiver { get; }
}
