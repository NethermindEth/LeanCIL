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
#:include DispatchThrows.cs

using System.Text.RegularExpressions;
using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;

var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/ManagedDispatch");
Directory.CreateDirectory(root);
var evidence = new GeneratedEvidence(root);
var rejected = new RejectedEvidence(root);
var dll = Path.Combine(root, "ManagedDispatch.dll");
string selector;
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var methods = module.GetType("Examples.ManagedDispatch").Methods;
    foreach (var method in methods.Where(method =>
        method.Name is "Repeat" or "Raise" or "Dispatch" or "Address" or "LocalEscape"))
    {
        var call = method.Body.Instructions.Single(instruction =>
            instruction.OpCode.Code is Code.Call or Code.Calli);
        if (call.Next?.OpCode.Code != Code.Ret) throw new Exception("Missing adjacent dispatch return");
        var processor = method.Body.GetILProcessor();
        if (method.Name == "Repeat")
        {
            // The handler dispatches itself indirectly, exercising a genuine cyclic catalog.
            processor.InsertBefore(call, Instruction.Create(OpCodes.Ldftn, (MethodReference)call.Operand));
            var signature = new CallSite(module.TypeSystem.Int32);
            signature.Parameters.Add(new ParameterDefinition(module.TypeSystem.Int32));
            call.OpCode = OpCodes.Calli;
            call.Operand = signature;
        }
        processor.InsertBefore(call, Instruction.Create(OpCodes.Tail));
    }
    selector = methods.Single(method => method.Name == "Dispatch").FullName;
    module.Write(dll);
}
CheckDispatchThrow(dll, selector, "System.Int32 Examples.ManagedDispatch::Raise(System.Int32)", "ArgumentException");
var normalDll = Path.Combine(root, "ManagedDispatchNormal.dll");
using (var module = ModuleDefinition.ReadModule(dll))
{
    var dispatch = module.GetType("Examples.ManagedDispatch").Methods.Single(method => method.Name == "Dispatch");
    var prefix = dispatch.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Tail);
    dispatch.Body.GetILProcessor().Remove(prefix);
    module.Write(normalDll);
}
var runtimeAddress = Assembly.Load(File.ReadAllBytes(dll)).GetType("Examples.ManagedDispatch")!
    .GetMethod("Address")!.CreateDelegate<Func<int, int>>();
if (runtimeAddress(3) != 17) throw new Exception("Runtime indirect tail cycle differs");
foreach (var name in new[] { "Address", "LocalEscape", "Dispatch", "DispatchNormal", "NullLength" })
{
    var output = Path.Combine(root, name);
    var entry = name.StartsWith("Dispatch", StringComparison.Ordinal) ? selector :
        $"ManagedDispatch::{name}({(name == "NullLength" ? "" : "int")})";
    Run(["dotnet", ExtractorPath, "extract", name == "DispatchNormal" ? normalDll : dll, entry, output]);
    var source = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
    var proof = Path.Combine(root, name + ".lean");
    var claims = new List<string>();
    const string memory = "{ allocations := fun _ => none, cells := fun _ _ => ⟨0, false⟩, " +
        "views := [], nextIdentity := 0 }";
    string RunCase(string args, int fuel = 128) =>
        $"CIL.Safety.invoke Extracted.program {fuel} 0 [{args}] dispatchMemory";
    if (name == "Address")
    {
        claims.Add($"({RunCase(".scalar (.i32 3)")}).map Prod.snd = .ok [.scalar (.i32 17)]");
    }
    else if (name == "LocalEscape")
    {
        claims.Add($"(match {RunCase(".scalar (.i32 42)")} with | .error fault => some fault.fault | " +
            ".ok _ => none) = some (.memory .expiredLifetime (.address ⟨1, 0⟩) 0)");
    }
    else if (name == "NullLength")
    {
        claims.Add($"(match {RunCase("")} with | .error fault => some fault.fault | " +
            ".ok _ => none) = some (.thrown .nullReference)");
    }
    else
    {
        // Stable identities come from the actual compiled metadata, not program positions.
        using var module = ModuleDefinition.ReadModule(dll);
        var methods = module.GetType("Examples.ManagedDispatch").Methods;
        var repeat = methods.Single(method => method.Name == "Repeat").MetadataToken.ToUInt32();
        var raise = methods.Single(method => method.Name == "Raise").MetadataToken.ToUInt32();
        var owner = module.Assembly.Name.FullName + "::Examples.ManagedDispatch";
        string Identity(uint token) => $"⟨{System.Text.Json.JsonSerializer.Serialize(owner)}, {token}, []⟩";
        string Table(params string[] targets) =>
            $".methodTable ⟨dispatchSignature, some #[{string.Join(", ", targets)}], none, " +
            $"{targets.Length}, by decide⟩";
        var table = Table(Identity(repeat), Identity(raise));
        string Args(string view, int index, int value) => $"{view}, .scalar (.i32 {index}), .scalar (.i32 {value})";
        claims.Add($"({RunCase(Args(table, 0, 3))}).map Prod.snd = .ok [.scalar (.i32 17)]");
        string Fault(string args, int fuel = 128) =>
            $"(match {RunCase(args, fuel)} with | .error fault => some fault.fault | .ok _ => none)";
        claims.Add($"{Fault(Args(table, 1, 2))} = some (.thrown .argument)");
        claims.Add($"{Fault(Args(table, 2, 0))} = some (.thrown .indexOutOfRange)");
        claims.Add($"{Fault(Args(".methodTable ⟨dispatchSignature, none, none, 0, by decide⟩", 0, 0))} = " +
            "some (.thrown .nullReference)");
        claims.Add($"{Fault(Args(Table(Identity(uint.MaxValue)), 0, 0))} = some .invalidState");
        claims.Add($"({RunCase(Args(table, 0, 3), 1)}).isOk = false");
    }
    File.WriteAllText(proof, source + "\nprivate def dispatchMemory : CIL.Safety.Memory := " + memory + "\n" + """
        private def dispatchSignature : CIL.ManagedSignature :=
          ⟨.primitive .int32,
            [.primitive .int32]⟩
        """ + "\ntheorem managed_dispatch_result :\n" + string.Join(" ∧\n", claims) +
        " := " + (claims.Count == 1 ? "by cil_kernel_rfl" :
            "by exact ⟨" + string.Join(", ", claims.Select(_ => "by cil_kernel_rfl")) + "⟩") +
        "\n#print axioms managed_dispatch_result\n");
    evidence.Add(proof, "PASS compiled typed indirect dispatch: " + name);
    if (name != "Address") continue;
    var call = SingleLink(source, 0, ".indirect ");
    var address = SingleLink(source, 0, ".address ");
    const string changeSignature = """
        fun op => match op with
          | .calli signature tail => .calli { signature with result := .void } tail
          | _ => op
        """;
    const string dropTail = "fun op => match op with | .calli s _ => .calli s false | _ => op";
    const string callCheck = "method0_calls_validated";
    const string flowCheck = "method0_features_validated";
    var signatureChange = changeSignature.ReplaceLineEndings(" ");
    var calls = NarrowEvidence(source, callCheck);
    var numericPointer = ForgeDecodedInstruction(calls, 0, address.Pc, "fun _ => .ldc_i8 0");
    var addressEntry = $"({address.Pc}, method0Link{address.Pc}), ";
    var numericWithoutLink = numericPointer.Replace(addressEntry, "", StringComparison.Ordinal);
    if (numericPointer == numericWithoutLink)
        throw new InvalidOperationException("Missing address entry before the indirect call");
    var flow = NarrowEvidence(source, flowCheck);
    var badIndex = ManagedPatterns.LinkTarget.Replace(call.Link, "method := 999999");
    var badOwner = call.Link.Replace("Examples.ManagedDispatch", "Examples.ForgedDispatch", StringComparison.Ordinal);
    const string checkedRaw = "method0Closed) method0Reachable method0";
    var convention = $$"""
        { method0Closed with code := method0Closed.code.modify {{call.Pc}} fun raw =>
            { raw with operand := match raw.operand with
              | .indirectCall result args hasThis explicitThis _ => .indirectCall result args hasThis explicitThis 1
              | operand => operand } }) method0Reachable method0
        """;
    var badConvention = calls.Replace(checkedRaw, convention, StringComparison.Ordinal);
    if (badIndex == call.Link || badOwner == call.Link || badConvention == calls)
        throw new InvalidOperationException("Missing managed target, owner or convention in Address");
    foreach (var (mutation, mutated, marker) in new[]
    {
        ("target", ForgeLink(calls, 0, call.Pc, badIndex), "ManagedCallsValid"),
        ("identity", ForgeLink(calls, 0, call.Pc, badOwner), "ManagedCallsValid"),
        ("address-target", ForgeLink(calls, 0, address.Pc, ".address 0"), "ManagedCallsValid"),
        ("signature", ForgeDecodedInstruction(calls, 0, call.Pc, signatureChange), "ManagedCallsValid"),
        ("numeric-pointer-link", numericPointer, "ManagedCallsValid"),
        ("numeric-pointer", numericWithoutLink, "ManagedCallsValid"),
        ("convention", badConvention, "ManagedCallsValid"),
        ("tail", ForgeDecodedInstruction(flow, 0, call.Pc, dropTail), "FeatureFlowValid")
    })
    {
        var path = Path.Combine(root, $"Rejected-{mutation}.lean");
        File.WriteAllText(path, mutated);
        rejected.Add(path, $"PASS exact managed dispatch evidence rejection: {mutation}", marker);
    }
}
foreach (var mutation in new[] { "convention", "prefix-entry" })
{
    var malformed = Path.Combine(root, "Malformed-" + mutation + ".dll");
    using (var module = ModuleDefinition.ReadModule(dll))
    {
        var dispatch = module.GetType("Examples.ManagedDispatch").Methods.Single(method => method.Name == "Dispatch");
        var call = dispatch.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Calli);
        if (mutation == "convention") ((CallSite)call.Operand).CallingConvention = MethodCallingConvention.C;
        else dispatch.Body.GetILProcessor().InsertBefore(call.Previous, Instruction.Create(OpCodes.Br, call));
        module.Write(malformed);
    }
    var result = Execute(["dotnet", ExtractorPath, "extract", malformed, selector,
        Path.Combine(root, "Malformed-" + mutation)]);
    var marker = mutation == "convention" ? "calling convention" : "tail";
    if (result.Code == 0 || !result.Output.Contains(marker, StringComparison.OrdinalIgnoreCase))
        throw new Exception("Incorrect managed metadata rejection: " + mutation + "\n" + result.Output);
    Console.WriteLine("PASS managed metadata rejection: " + mutation);
}
var valuesDll = Path.Combine(root, "IndirectValuesTail.dll");
using (var module = ModuleDefinition.ReadModule(assembly))
{
    foreach (var method in module.GetType("Examples.IndirectValues").Methods.Where(method => method.IsPublic))
    {
        var call = method.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Calli);
        method.Body.GetILProcessor().InsertBefore(call, Instruction.Create(OpCodes.Tail));
    }
    module.Write(valuesDll);
}
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var entries = module.GetType("Examples.IndirectValues").Methods.Where(method => method.IsPublic)
        .SelectMany(method => new[] { false, true }.Select(tail =>
            (Method: method, Tail: tail, Name: method.Name + (tail ? "Tail" : "")))).ToArray();
    ExtractBatch("extract", null, entries.Select(entry => new GeneratedExtraction(
        entry.Tail ? valuesDll : assembly, entry.Method.FullName, Path.Combine(root, entry.Name))));
    foreach (var entry in entries)
    {
        var source = File.ReadAllText(Path.Combine(root, entry.Name, "Extracted.lean"));
        var vector = entry.Method.Name == "Vector";
        var reference = entry.Method.Name == "Reference";
        var shape = vector ? ".vector128" : ".aggregate 16";
        var full = vector ? ".v128 7" : ".aggregate (List.replicate 16 7)";
        var partial = $".snapshot ({shape}) ((7, true) :: List.replicate 15 (9, false))";
        string Invoke(string value) =>
            $"CIL.Safety.invoke Extracted.program 64 0 [{value}] valueMemory";
        var argument = reference ? ".reference (.address ⟨0, 0⟩)" : $".scalar ({full})";
        var expected = reference ? ".aggregate (List.replicate 16 7)" : full;
        var claims = new List<string>
        {
            $"({Invoke(argument)}).toOption.map Prod.snd = some [.scalar ({expected})]"
        };
        if (!reference)
            claims.Add($"({Invoke($".scalar ({partial})")}).toOption.map Prod.snd = some [.scalar ({partial})]");
        if (vector)
            claims.Add($"({Invoke(".scalar (.v128Low64 7)")}).isOk = false");
        var proof = Path.Combine(root, entry.Name + ".lean");
        File.WriteAllText(proof, source + """

            /-- Supplied aggregate storage has live checked bounds and readable contents. -/
            private def valueMemory : CIL.Safety.Memory := {
              allocations := fun identity => if identity == 0 then
                some ⟨.managedHeap, ⟨16, 16, []⟩, true, [16]⟩ else none
              cells := fun _ _ => ⟨7, true⟩
              views := [⟨0, 0, 16, true, true⟩]
              nextIdentity := 1 }
            """ + "\n/-- Indirect calls preserve checked value contents and initialization masks. -/\n" +
            "theorem indirect_value_result :\n" + string.Join(" ∧\n", claims) +
            " := by decide +kernel" +
            "\n#print axioms indirect_value_result\n");
        evidence.Add(proof, "PASS aggregate/vector indirect transfer: " + entry.Name);
        if (entry.Name != "Generic") continue;
        var call = SingleLink(source, 0, ".indirect ");
        var owner = System.Text.Json.JsonSerializer.Serialize(
            $"{module.Assembly.Name.FullName}::Examples.IndirectValues/Pair");
        var forged = $$"""
            fun op => match op with
              | .calli signature tail =>
                .calli { signature with result := .aggregate {{owner}} 0 } tail
              | _ => op
            """;
        var narrowed = NarrowEvidence(source, "method0_calls_validated");
        var path = Path.Combine(root, "Rejected-aggregate-identity.lean");
        File.WriteAllText(path, ForgeDecodedInstruction(narrowed, 0, call.Pc, forged.ReplaceLineEndings(" ")));
        rejected.Add(path, "PASS distinct aggregate callable identity rejected", "ManagedCallsValid");
        foreach (var (label, pattern) in new[]
        {
            ("calli-layout", ManagedPatterns.IndirectCallLayout),
            ("address-layout", ManagedPatterns.ReturnLayout),
            ("address-type-argument", ManagedPatterns.TypeArgumentLayout)
        })
        {
            var match = pattern.Match(narrowed);
            if (!match.Success) throw new Exception("Missing raw callable layout: " + label);
            var changed = narrowed.Replace(match.Value, match.Groups[1].Value + "999999", StringComparison.Ordinal);
            var invalid = Path.Combine(root, "Rejected-" + label + ".lean");
            File.WriteAllText(invalid, changed);
            rejected.Add(invalid, "PASS raw callable layout binding: " + label, "ManagedCallsValid");
        }
        var local = NarrowEvidence(source, "method0_specialization_validated")
            .Replace("by constructor <;> rfl", "by decide +kernel", StringComparison.Ordinal);
        var signature = ManagedPatterns.FunctionPointerLayout.Match(local);
        if (!signature.Success) throw new Exception("Missing callable local type");
        var invalidLocal = Path.Combine(root, "Rejected-local-layout.lean");
        File.WriteAllText(invalidLocal,
            local.Replace(signature.Value, signature.Groups[1].Value + "999999", StringComparison.Ordinal));
        rejected.Add(invalidLocal, "PASS raw callable local layout binding", ClosedArgumentsMismatch);
    }
}
evidence.Check();
rejected.Check();

/// <summary>The patterns that find generated text to mutate.</summary>
static partial class ManagedPatterns
{
    /// <summary>The method a link names.</summary>
    [GeneratedRegex(@"method := \d+")]
    internal static partial Regex LinkTarget { get; }

    // Each layout pattern captures the text before the layout index it ends with.
    const string ScopedIdentity = """\("[^"]+" \+\+ "[^"]+"\)""";

    [GeneratedRegex($"""(\.indirectCall \(\.aggregate {ScopedIdentity} )\d+""")]
    internal static partial Regex IndirectCallLayout { get; }

    [GeneratedRegex($$"""(\.call \{[^\r\n]*?returnType := \.aggregate {{ScopedIdentity}} )\d+""")]
    internal static partial Regex ReturnLayout { get; }

    [GeneratedRegex($"""(typeArguments := \[\.aggregate {ScopedIdentity} )\d+""")]
    internal static partial Regex TypeArgumentLayout { get; }

    [GeneratedRegex($"""(locals := \[\.functionPointer \(\.aggregate {ScopedIdentity} )\d+""")]
    internal static partial Regex FunctionPointerLayout { get; }
}
