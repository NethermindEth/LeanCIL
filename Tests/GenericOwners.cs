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
#:include PinnedMetadata.cs

using System.Reflection;
using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Nethermind.LeanCIL;

var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/GenericOwners");
Directory.CreateDirectory(root);
// Foreign owners cannot be serialized as distinct CLI slots; check the in-memory metadata boundary.
using (var pinned = new PinnedMetadata(Assembly.LoadFrom(ExtractorPath), assembly))
{
    var module = pinned.Module;
    var caller = module.Types.Single(type => type.Name == "GenericOwners").Methods
        .Single(method => method.Name == "Identity");
    var target = (MethodReference)caller.Body.Instructions.Single(instruction =>
        instruction.OpCode.Code == Code.Call).Operand;
    var foreignOwner = module.Types.Single(type => type.Name == "OwnerOuter`1");
    target.Resolve().Body.Variables.Add(new VariableDefinition(foreignOwner.GenericParameters[0]));
    var specialization = Assembly.LoadFrom(ExtractorPath).GetType("Nethermind.LeanCIL.MethodSpecialization")!;
    var instance = Activator.CreateInstance(specialization, BindingFlags.Instance | BindingFlags.Public |
        BindingFlags.NonPublic, null, [module, "scalar"], null)!;
    try
    {
        specialization.GetMethod("Instantiate", BindingFlags.Instance | BindingFlags.NonPublic)!
            .Invoke(instance, [target]);
        throw new InvalidOperationException("Foreign generic owner was accepted");
    }
    catch (TargetInvocationException error) when (error.InnerException is InvalidDataException invalid &&
        invalid.Message.Contains("Foreign generic parameter owner", StringComparison.Ordinal))
    {
        Console.WriteLine("PASS rejected foreign generic parameter owner");
    }

    // An open span over a generic parameter keys an imported definition, but never crosses as a closed type.
    var spanType = module.GetType("Examples.SpanHelpers").Methods
        .Single(method => method.Name == "Count").Parameters[0].ParameterType;
    MethodInfo Reader(string typeName, string methodName) =>
        specialization.Assembly.GetType("Nethermind.LeanCIL." + typeName)!
            .GetMethod(methodName, BindingFlags.Static | BindingFlags.NonPublic)!;
    if (Reader("ContractMethodMetadata", "OpenType").Invoke(null, [spanType]) is not string openKey ||
        !openKey.StartsWith("generic:", StringComparison.Ordinal))
        throw new InvalidOperationException("An open span signature was not keyed as a generic instance");
    try
    {
        Reader("ContractType", "Read").Invoke(null, [spanType]);
        throw new InvalidOperationException("Imported span signature was accepted by ContractType");
    }
    catch (TargetInvocationException error) when (error.InnerException is InvalidDataException invalid &&
        invalid.Message.Contains("Unsupported imported signature type", StringComparison.Ordinal))
    {
        Console.WriteLine("PASS an open span signature is keyed as a generic instance and rejected as a closed type");
    }
}
RequireLeanFixtures("CIL.Extraction.Translation", "CIL.SymbolicExecution");
var evidence = new GeneratedEvidence(root);
var rejected = new RejectedEvidence(root);
var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.GenericOwners")!;

string ChangeDefinition(string source, string name, Func<string, string> change)
{
    var match = UniqueDefinition(source, name);
    var replacement = change(match.Value);
    if (replacement == match.Value) throw new InvalidOperationException("Mutation did not change " + name);
    return source[..match.Index] + replacement + source[(match.Index + match.Length)..];
}

foreach (var name in new[] { "Identity", "Combined", "Nested", "NestedHelper", "Repeated", "Address" })
{
    var expected = name == "Repeated" ? 84u : 42u;
    if (!Equals(runtime.GetMethod(name)!.Invoke(null, [42u]), expected))
        throw new InvalidOperationException("Unexpected CLR generic-owner result: " + name);
    var output = Path.Combine(root, name);
    Run(["dotnet", ExtractorPath, "extract", assembly, $"GenericOwners::{name}(uint)", output]);
    var source = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
    if (DefinedMethods(source).Length != 2)
        throw new InvalidOperationException("Closed specialization was duplicated: " + name);
    var proof = source + $$"""

        /-- The compiled closed-owner call agrees with the CLR, including repeated cached calls. -/
        theorem generic_owner_result :
            (CIL.Safety.invoke Extracted.program 64 0 [.scalar (.i32 42)]
              { allocations := fun _ => none, cells := fun _ _ => ⟨0, false⟩,
                views := [], nextIdentity := 0 }).map Prod.snd = .ok [.scalar (.i32 {{expected}})] :=
              by cil_kernel_rfl
        #print axioms generic_owner_result
        """;
    if (name == "Combined")
    {
        var specialization = NarrowEvidence(source, "method1_specialization_validated");
        var calls = SeparateClosedBody(NarrowEvidence(source, "method0_calls_validated"), 0);
        proof += "\n" + CheckedEvidenceControl(source, specialization, ["method1_specialization_validated"], 0);
        proof += "\n" + CheckedEvidenceControl(source, calls, ["method0_calls_validated"], 1);
        var cases = new (string Name, string Source)[]
        {
            ("swapped", ChangeDefinition(specialization, "method1TypeArgumentsRaw", line =>
                line.Replace(".primitive .uint32", "TemporaryType", StringComparison.Ordinal)
                    .Replace(".primitive .uint64", ".primitive .uint32", StringComparison.Ordinal)
                    .Replace("TemporaryType", ".primitive .uint64", StringComparison.Ordinal))),
            ("omitted", ChangeDefinition(specialization, "method1TypeArgumentsRaw", line =>
                line.Replace(", .primitive .uint64", "", StringComparison.Ordinal))),
            ("arity", ChangeDefinition(calls, "method0Closed", line =>
                line.Replace("ownerArgumentCount := 1", "ownerArgumentCount := 0", StringComparison.Ordinal))),
            ("owner", ChangeDefinition(calls, "method0Closed", line =>
                line.Replace("Examples.OwnerHelper", "Examples.OwnerOuter", StringComparison.Ordinal)))
        };
        foreach (var mutation in cases)
        {
            var path = Path.Combine(root, mutation.Name + ".lean");
            File.WriteAllText(path, mutation.Source);
            rejected.Add(path, "PASS independently rejected generic owner evidence: " + mutation.Name);
        }
    }
    var proofPath = Path.Combine(root, name + ".lean");
    File.WriteAllText(proofPath, proof);
    evidence.Add(proofPath, "PASS closed generic owner: " + name);
}

// Generic helpers call span members on owners built from their own parameters: `!!0` in
// SpanHelpers, `!0` in OwnerHelper<T> and `!1` in OwnerOuter<T>.Inner<U>. Byte i holds i.
var words = Enumerable.Range(0, 32).Select(index => (byte)index).ToArray();
string Word(int index) =>
    BitConverter.ToUInt64(words, index * 8).ToString(System.Globalization.CultureInfo.InvariantCulture);
const string spanMemory = """

    /-- Readable caller storage whose byte at offset `i` is `i`. -/
    def spanMemory : CIL.Safety.Memory :=
      { allocations := fun identity => if identity == 0 then
          some ⟨.callerStack, ⟨32, 8, []⟩, true, [32]⟩ else none
        cells := fun _ offset => ⟨BitVec.ofNat 8 offset, true⟩
        views := [⟨0, 0, 32, true, true⟩], nextIdentity := 1 }
    """;
var spanCases = new (string Name, string Result)[]
{
    ("SpanFirst", ".i64 " + Word(0)), ("SpanCount", ".i32 4"), ("SpanSecond", ".i64 " + Word(1)),
    ("OwnerSpanFirst", ".i64 " + Word(0)), ("NestedSpanFirst", ".i64 " + Word(0))
};
var spanSources = new Dictionary<string, string>();
foreach (var (name, result) in spanCases)
{
    var output = Path.Combine(root, name);
    var parameter = "System.ReadOnlySpan`1<ulong>" + (name == "SpanFirst" ? "&" : "");
    Run(["dotnet", ExtractorPath, "extract", assembly, $"GenericOwners::{name}({parameter})", output]);
    var source = spanSources[name] = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
    var proof = source + spanMemory + $$"""

        /-- The specialized helper reads the caller's four-word readonly view. -/
        theorem generic_span_result :
            (CIL.Safety.invoke Extracted.program 64 0 [.bufferSpan ⟨.address ⟨0, 0⟩, 4, 8, false⟩]
              spanMemory).map Prod.snd = .ok [.scalar ({{result}})] := by rfl
        #print axioms generic_span_result
        """;
    var proofPath = Path.Combine(root, name + ".lean");
    File.WriteAllText(proofPath, proof);
    evidence.Add(proofPath, "PASS generic span member call: " + name);
}

var spanEntries = new (string Name, string Selector, string[] Arguments, string Values, string Result)[]
{
    ("MethodSpanEntry", "Examples.SpanHelpers::First(System.ReadOnlySpan`1<T>&)",
        ["System.UInt64"], ".bufferSpan ⟨.address ⟨0, 0⟩, 4, 8, false⟩", ".scalar (.i64 " + Word(0) + ")"),
    ("OwnerSpanEntry", "Examples.OwnerHelper`1::First(System.ReadOnlySpan`1<T>)",
        ["System.UInt64"], ".bufferSpan ⟨.address ⟨0, 0⟩, 4, 8, false⟩", ".scalar (.i64 " + Word(0) + ")"),
    ("NestedSpanEntry", "Examples.OwnerOuter`1/Inner`1::First(System.ReadOnlySpan`1<U>)",
        ["System.UInt32", "System.UInt64"], ".bufferSpan ⟨.address ⟨0, 0⟩, 4, 8, false⟩",
        ".scalar (.i64 " + Word(0) + ")"),
    ("SpanReturnEntry", "Examples.SpanHelpers::Tail(System.ReadOnlySpan`1<T>)",
        ["System.UInt64"], ".bufferSpan ⟨.address ⟨0, 0⟩, 4, 8, false⟩",
        ".bufferSpan ⟨.address ⟨0, 8⟩, 3, 8, false⟩"),
    ("ClosedStructSpanEntry", "Examples.OwnerHelper`1::CopyFirst(System.ReadOnlySpan`1<byte>,System.Span`1<byte>)",
        ["Examples.PackedLeaf"],
        ".bufferSpan ⟨.address ⟨0, 0⟩, 1, 1, false⟩, .bufferSpan ⟨.address ⟨0, 16⟩, 1, 1, true⟩",
        ".scalar (.i32 1)")
};
foreach (var (name, selector, arguments, values, result) in spanEntries)
{
    var output = Path.Combine(root, name);
    Run(["dotnet", ExtractorPath, "extract", assembly, selector, output,
        .. arguments.SelectMany(argument => new[] { "--type-argument", argument })]);
    var source = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
    var proofPath = Path.Combine(root, name + ".lean");
    File.WriteAllText(proofPath, source + spanMemory + $$"""

        /-- A directly selected closed generic span entry executes with the supplied caller views. -/
        theorem generic_span_entry :
            (CIL.Safety.invoke Extracted.program 64 0 [{{values}}]
              spanMemory).map Prod.snd = .ok [{{result}}] := by rfl
        #print axioms generic_span_entry
        """);
    if (name == "ClosedStructSpanEntry")
    {
        File.AppendAllText(proofPath, $$"""

            /-- The mutable span receives the source byte, replacing its original byte at offset 16. -/
            theorem generic_span_write :
                (CIL.Safety.invoke Extracted.program 64 0 [{{values}}]
                  spanMemory).map (fun result => result.1.cells 0 16) = .ok ⟨0, true⟩ := by rfl
            #print axioms generic_span_write
            """);
    }
    evidence.Add(proofPath, "PASS closed generic span entry: " + name);
}

// Forged call targets must fail instantiation itself, not a later obligation.
Dictionary<string, string> Identities(string source) => ExternalIdentity.Matches(source)
    .ToDictionary(match => match.Groups[1].Value, match => IdentityText.ReadLiteral(match.Groups[2].Value));
string Target(string source, string text) =>
    Identities(source).Single(identity => identity.Value.Contains(text, StringComparison.Ordinal)).Key;
// Replace a target reference with a literal copy of its identity, edited in one place.
string Forge(string source, string line, string text, string from, string to)
{
    var target = Target(source, text);
    return line.Replace(target, System.Text.Json.JsonSerializer.Serialize(
        Identities(source)[target].Replace(from, to, StringComparison.Ordinal)), StringComparison.Ordinal);
}
const string closedItem = "<System.UInt64>::get_Item(";
var targetCases = new List<(string Name, string Fixture, string Definition, Func<string, string, string> Change)>
{
    ("unsubstituted", "SpanSecond", "method1Closed", (source, line) => line.Replace(
        Target(source, closedItem), Target(source, "<!!0>::get_Item("), StringComparison.Ordinal)),
    ("instantiation", "SpanSecond", "method1Closed", (source, line) =>
        Forge(source, line, closedItem, "<System.UInt64>", "<System.UInt32>")),
    ("member", "SpanSecond", "method1Closed", (source, line) => line
        .Replace(Target(source, closedItem), "SwappedTarget", StringComparison.Ordinal)
        .Replace(Target(source, "<System.UInt64>::Slice("), Target(source, closedItem), StringComparison.Ordinal)
        .Replace("SwappedTarget", Target(source, "<System.UInt64>::Slice("), StringComparison.Ordinal)),
    ("owner", "SpanSecond", "method1Closed", (source, line) =>
        Forge(source, line, closedItem, "System.ReadOnlySpan`1<", "System.Span`1<")),
    // An owner parameter spelling cannot stand for the method's own parameter.
    ("open-spelling", "SpanSecond", "method1Original", (source, line) =>
        Forge(source, line, "<!!0>::get_Item(", "<!!0>", "<!0>")),
    ("owner-argument", "OwnerSpanFirst", "method1Closed", (source, line) =>
        Forge(source, line, closedItem, "<System.UInt64>", "<System.UInt32>")),
    // `!1` is Inner's U = ulong; the outer owner's T = uint must not be substituted.
    ("nested-position", "NestedSpanFirst", "method1Closed", (source, line) =>
        Forge(source, line, closedItem, "<System.UInt64>", "<System.UInt32>"))
};
foreach (var (name, fixture, definition, change) in targetCases)
{
    var narrowed = NarrowEvidence(spanSources[fixture], "method1_specialization_validated");
    var path = Path.Combine(root, "target-" + name + ".lean");
    File.WriteAllText(path, ChangeDefinition(narrowed, definition, line => change(narrowed, line)));
    rejected.Add(path, "PASS rejected generic span call target: " + name, "Extraction.instantiateMethod");
}
// A static method of a generic class is itself the entry; `--type-argument` closes its owner.
{
    var output = Path.Combine(root, "OwnerEntry");
    Run(["dotnet", ExtractorPath, "extract", assembly, "Examples.OwnerHelper`1::Identity(T)", output,
        "--type-argument", "System.UInt32"]);
    var source = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
    if (!source.Contains("ownerArgumentCount := 1", StringComparison.Ordinal))
        throw new InvalidOperationException("Generic class entry did not close its owner");
    var proofPath = Path.Combine(root, "OwnerEntry.lean");
    File.WriteAllText(proofPath, source + """

        /-- The entry `OwnerHelper<uint>.Identity` returns its argument. -/
        theorem generic_owner_entry :
            (CIL.Safety.invoke Extracted.program 64 0 [.scalar (.i32 42)]
              { allocations := fun _ => none, cells := fun _ _ => ⟨0, false⟩,
                views := [], nextIdentity := 0 }).map Prod.snd = .ok [.scalar (.i32 42)] := rfl
        #print axioms generic_owner_entry
        """);
    evidence.Add(proofPath, "PASS generic class entry: OwnerHelper<uint>.Identity");
    // Owner arguments follow ECMA-335 numbering: the outer `T` before the nested `U`.
    var nested = Path.Combine(root, "NestedEntry");
    Run(["dotnet", ExtractorPath, "extract", assembly, "Examples.OwnerOuter`1/Inner`1::Identity(U)", nested,
        "--type-argument", "System.UInt64", "--type-argument", "System.UInt32"]);
    var nestedPath = Path.Combine(root, "NestedEntry.lean");
    File.WriteAllText(nestedPath, File.ReadAllText(Path.Combine(nested, "Extracted.lean")) + """

        /-- The entry `OwnerOuter<ulong>.Inner<uint>.Identity` takes and returns the inner `uint`. -/
        theorem nested_owner_entry :
            (CIL.Safety.invoke Extracted.program 64 0 [.scalar (.i32 42)]
              { allocations := fun _ => none, cells := fun _ _ => ⟨0, false⟩,
                views := [], nextIdentity := 0 }).map Prod.snd = .ok [.scalar (.i32 42)] := rfl
        #print axioms nested_owner_entry
        """);
    evidence.Add(nestedPath, "PASS nested generic class entry: OwnerOuter<ulong>.Inner<uint>.Identity");
    // A generic entry over a supplied table; the closed address in `Address` is its only target.
    var table = Path.Combine(root, "TableFirst");
    Run(["dotnet", ExtractorPath, "extract", assembly,
        "Examples.GenericOwners::TableFirst(method System.UInt32 *(System.UInt32)[],System.UInt32)", table,
        "--type-argument", "System.UInt64"]);
    var tableSource = File.ReadAllText(Path.Combine(table, "Extracted.lean"));
    var target = OwnerHelperIdentity.Match(tableSource);
    if (!target.Success) throw new InvalidOperationException("Closed generic address was not catalogued");
    var tablePath = Path.Combine(root, "TableFirst.lean");
    File.WriteAllText(tablePath, tableSource + $$"""

        open CIL in
        /-- The entry `TableFirst<ulong>` calls the catalogued `OwnerHelper<uint>.Identity`. -/
        theorem generic_table_entry :
            (CIL.Safety.invoke Extracted.program 64 0
              [.methodTable ⟨⟨.primitive .uint32,
                [.primitive .uint32]⟩, some #[{{target.Groups[1].Value}}], none, 1,
                by decide⟩,
                .scalar (.i32 42)]
              { allocations := fun _ => none, cells := fun _ _ => ⟨0, false⟩,
                views := [], nextIdentity := 0 }).map Prod.snd = .ok [.scalar (.i32 42)] := by cil_kernel_rfl
        #print axioms generic_table_entry
        """);
    evidence.Add(tablePath, "PASS generic entry over a supplied table: TableFirst<ulong>");
    var unclosed = Execute(["dotnet", ExtractorPath, "extract", assembly, "Examples.OwnerHelper`1::Identity(T)",
        Path.Combine(root, "OwnerEntryUnclosed")]);
    if (unclosed.Code == 0 || !unclosed.Output.Contains("followed by 1 for Examples.OwnerHelper`1",
            StringComparison.Ordinal))
        throw new InvalidOperationException("Unclosed generic class entry was not rejected: " + unclosed.Output);
    Console.WriteLine("PASS rejected generic class entry without owner type arguments");
}
evidence.Check();
rejected.Check();

partial class Program
{
    [GeneratedRegex("""(?m)^def (externalIdentity\d+) : String := Extraction\.storedString .* """ +
        """("(?:\\.|[^"\\])*") \(by""")]
    private static partial Regex ExternalIdentity { get; }

    [GeneratedRegex(@"identity := (\{ owner := ""[^""]*::Examples\.OwnerHelper\\u00601"", [^}]*\})")]
    private static partial Regex OwnerHelperIdentity { get; }
}
