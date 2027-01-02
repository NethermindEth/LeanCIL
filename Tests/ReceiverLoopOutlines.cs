#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include OutlinePatterns.cs

using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;

using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
foreach (var methodName in new[] { "Drain", "Clear" })
{
    var root = At("artifacts/ReceiverLoopOutlines/" + methodName);
    Directory.CreateDirectory(root);
    string[] Cli(params string[] arguments) => ["dotnet", ExtractorPath, .. arguments];
    var selector = $"OutlineCountdown::{methodName}()";
    var extraction = Path.Combine(root, "Drain");
    Run(Extract("extract", assembly, "Examples", selector, extraction));
    var outline = Path.Combine(root, "Outline.lean");
    File.Delete(outline);
    Run(Cli("new-proof", extraction, outline));
    var source = File.ReadAllText(outline).ReplaceLineEndings("\n");
    if (source.Contains("-- not outlined:", StringComparison.Ordinal))
        throw new InvalidOperationException("Receiver loop left an execution hole:\n" + source);
    source = ReceiverImport.Replace(source, "import Extracted");
    source = OutlinePrecondition.Replace(source, "$1 True");
    source = OutlinePostcondition.Replace(source, """
        $1
          ∀ remaining count : W64,
            Contents initial outlineCountdown 8 [remaining] →
            Contents initial (outlineCountdown.element 1 8) 8 [count] →
            result = count + remaining ∧ Contents final outlineCountdown 8 [0] ∧
              Contents final (outlineCountdown.element 1 8) 8 [result]
        """);
    source = ReceiverInvariant.Replace(source, """
        $1
          ∀ remaining count : W64,
            Contents initial outlineCountdown 8 [remaining] →
            Contents initial (outlineCountdown.element 1 8) 8 [count] →
            state.count + state.remaining = count + remaining
        """);
    source = InvariantCase.Replace(source, """
        case invariant =>
              intro remaining count first second
              have left := (remainingRead.load_word (index := 0) rfl).symm.trans
                (first.load_word (index := 0) rfl)
              have right := (countRead.load_word (index := 0) rfl).symm.trans
                (second.load_word (index := 0) rfl)
              simp only [Except.ok.injEq, CIL.Value.i64.injEq] at left right
              change state.count + state.remaining = count + remaining
              rw [left, right]
        """, 1);
    source = InvariantCase.Replace(source, """
        case invariant =>
                intro remaining count first second
                have previous := invariantHeld remaining count first second
                change (state.count + 1) + (state.remaining - 1) = count + remaining
                bv_omega
        """, 1);
    source = source.Replace("all_goals sorry -- Required postcondition at this return", """
        all_goals
              simp only [leaveFrame, List.foldl_nil]
              intro remaining count first second
              have total := invariantHeld remaining count first second
              exact ⟨by simpa [branch2] using total,
                by simpa [branch2] using state.remainingRead, state.countRead⟩
        """, StringComparison.Ordinal);
    if (methodName == "Clear")
        source = source.Replace("result = count + remaining", "True", StringComparison.Ordinal)
            .Replace("8 [result]", "8 [count + remaining]", StringComparison.Ordinal)
            .Replace("⟨by simpa [branch2] using total,", "⟨True.intro,", StringComparison.Ordinal)
            .Replace("state.countRead⟩", "by simpa [show state.count = count + remaining by " +
                "simpa [branch2] using total] using state.countRead⟩", StringComparison.Ordinal);
    if (source.Contains("=> sorry", StringComparison.Ordinal) || source.Contains(":= sorry", StringComparison.Ordinal))
        throw new InvalidOperationException("Unfilled receiver-loop obligations");
    var proof = Path.Combine(root, "Filled.lean");
    File.WriteAllText(proof, source);
    Run(Cli("verify", extraction, "--proof", proof));
    foreach (var mutation in new[] { "wrong-count", "nondecreasing" })
    {
        var output = Path.Combine(root, mutation);
        Directory.CreateDirectory(output);
        var dll = Path.Combine(output, "Examples.dll");
        using (var module = ModuleDefinition.ReadModule(assembly))
        {
            var method = module.GetType("Examples.OutlineCountdown").Methods
                .Single(method => method.Name == methodName);
            var operation = method.Body.Instructions.Single(instruction => instruction.OpCode.Code ==
                (mutation == "wrong-count" ? Code.Add : Code.Sub));
            operation.OpCode = mutation == "wrong-count" ? OpCodes.Sub : OpCodes.Add;
            module.Write(dll);
        }
        Run(Extract("extract", dll, "Examples", selector, output));
        if (mutation == "nondecreasing")
        {
            var draft = Path.Combine(output, "Outline.lean");
            File.Delete(draft);
            Run(Cli("new-proof", output, draft));
            RequireManualMeasure(mutation, draft);
        }
        var rejected = Execute(Cli("verify", output, "--proof", proof));
        if (rejected.Code == 0 || !rejected.Output.Contains("Lean could not prove", StringComparison.Ordinal) ||
            File.Exists(Path.Combine(output, "verified.json")))
            throw new InvalidOperationException("Receiver-loop mutation was not rejected during proof checking:\n" +
                rejected.Output);
    }
    Console.WriteLine("PASS receiver loop termination, accumulated count, field contents, frame " +
        "and mutation rejection");
}

var doWhileRoot = At("artifacts/ReceiverLoopOutlines/DoWhile");
Run(Extract("extract", assembly, "Examples", "OutlineCountdown::DrainAtLeastOnce()", doWhileRoot));
var doWhileProof = Path.Combine(doWhileRoot, "Outline.lean");
File.Delete(doWhileProof);
Run(["dotnet", ExtractorPath, "new-proof", doWhileRoot, doWhileProof]);
RequireManualMeasure("do/while", doWhileProof);
var unfinished = Execute(["dotnet", ExtractorPath, "verify", doWhileRoot, "--proof", doWhileProof]);
if (unfinished.Code == 0 || !unfinished.Output.Contains("Unapproved proof axioms: sorryAx", StringComparison.Ordinal))
    throw new InvalidOperationException("The do/while outline failed before its open obligations:\n" +
        unfinished.Output);
Console.WriteLine("PASS do/while receiver outline elaborates and rejects unfilled proof obligations");

var literalRoot = At("artifacts/ReceiverLoopOutlines/Literals");
Directory.CreateDirectory(literalRoot);
var literals = Path.Combine(literalRoot, "Examples.dll");
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var countdown = module.GetType("Examples.OutlineCountdown");
    var body = countdown.Methods.Single(method => method.Name == "Clear").Body;
    var il = body.GetILProcessor();
    var exit = body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Ret);
    // Store -1 both ways on loop exit. Sign extension and zero extension give different 64-bit values.
    foreach (var (field, conversion) in new[] { ("Remaining", OpCodes.Conv_I8), ("Count", OpCodes.Conv_U8) })
    {
        il.InsertBefore(exit, il.Create(OpCodes.Ldarg_0));
        il.InsertBefore(exit, il.Create(OpCodes.Ldc_I4_M1));
        il.InsertBefore(exit, il.Create(conversion));
        il.InsertBefore(exit, il.Create(OpCodes.Stfld, countdown.Fields.Single(item => item.Name == field)));
    }
    module.Write(literals);
}
Run(Extract("extract", literals, "Examples", "OutlineCountdown::Clear()", literalRoot));
var literalProof = Path.Combine(literalRoot, "Outline.lean");
File.Delete(literalProof);
Run(["dotnet", ExtractorPath, "new-proof", literalRoot, literalProof]);
var literalSource = File.ReadAllText(literalProof);
if (literalSource.Contains("-- not outlined:", StringComparison.Ordinal))
    throw new InvalidOperationException("Receiver loop with literal stores left an execution hole");
literalSource = OutlinePrecondition.Replace(literalSource, "$1 True");
literalSource = OutlinePostcondition.Replace(literalSource, """
    $1
      Contents final outlineCountdown 8 [(-1 : W64)] ∧
        Contents final (outlineCountdown.element 1 8) 8 [(4294967295 : W64)]
    """);
literalSource = ReceiverInvariant.Replace(literalSource, "$1 True");
literalSource = InvariantCase.Replace(literalSource, "case invariant => exact True.intro");
literalSource = literalSource.Replace("all_goals sorry -- Required postcondition at this return", """
    all_goals
            simp only [leaveFrame, List.foldl_nil]
            exact ⟨by assumption, by assumption⟩
    """, StringComparison.Ordinal);
File.WriteAllText(literalProof, literalSource);
Run(["dotnet", ExtractorPath, "verify", literalRoot, "--proof", literalProof]);
Console.WriteLine("PASS receiver loop stores sign-extended and zero-extended literals on exit");

foreach (var shape in new[]
    { "renamed", "widened", "widened-unsigned", "decoy", "other-source", "step-two", "overwritten", "skipped" })
{
    var root = At("artifacts/ReceiverLoopOutlines/" + shape);
    Directory.CreateDirectory(root);
    var dll = Path.Combine(root, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var countdown = module.GetType("Examples.OutlineCountdown");
        var other = countdown.Fields.Single(field => field.Name == "Remaining");
        var counter = countdown.Fields.Single(field => field.Name == "Count");
        counter.Name = "Credits";
        var body = countdown.Methods.Single(method => method.Name == "Clear").Body;
        body.Instructions.Clear();
        var il = body.GetILProcessor();
        var test = il.Create(OpCodes.Ldarg_0);
        var start = il.Create(OpCodes.Ldarg_0);
        il.Emit(OpCodes.Br_S, test);
        il.Append(start);
        if (shape == "skipped")
        {
            il.Emit(OpCodes.Ldfld, other);
            il.Emit(OpCodes.Brtrue_S, test);
            il.Emit(OpCodes.Ldarg_0);
        }
        il.Emit(OpCodes.Ldarg_0);
        il.Emit(OpCodes.Ldfld, shape == "other-source" ? other : counter);
        if (shape is "widened" or "widened-unsigned")
        {
            il.Emit(OpCodes.Ldc_I4_1);
            il.Emit(shape == "widened" ? OpCodes.Conv_I8 : OpCodes.Conv_U8);
        }
        else il.Emit(OpCodes.Ldc_I8, shape == "step-two" ? 2L : 1L);
        il.Emit(OpCodes.Sub);
        il.Emit(OpCodes.Stfld, counter);
        if (shape == "overwritten")
        {
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldc_I8, 1L);
            il.Emit(OpCodes.Stfld, counter);
        }
        il.Append(test);
        il.Emit(OpCodes.Ldfld, shape == "decoy" ? other : counter);
        il.Emit(OpCodes.Brtrue_S, start);
        il.Emit(OpCodes.Ret);
        module.Write(dll);
    }
    Run(Extract("extract", dll, "Examples", "OutlineCountdown::Clear()", root));
    var proof = Path.Combine(root, "Outline.lean");
    File.Delete(proof);
    Run(["dotnet", ExtractorPath, "new-proof", root, proof]);
    if (shape is not ("renamed" or "widened" or "widened-unsigned"))
    {
        RequireManualMeasure(shape, proof);
        continue;
    }

    // The counter is the second field. Prove its final value for every starting value.
    var source = OutlinePrecondition.Replace(File.ReadAllText(proof), "$1 True");
    source = OutlinePostcondition.Replace(source, "$1\n  Contents final (outlineCountdown.element 1 8) 8 [0]");
    source = ReceiverInvariant.Replace(source, "$1 True");
    source = InvariantCase.Replace(source, "case invariant => exact True.intro");
    source = source.Replace("all_goals sorry -- Required postcondition at this return", """
        all_goals
              simp only [leaveFrame, List.foldl_nil]
              simpa [Postcondition, branch2] using state.creditsRead
        """, StringComparison.Ordinal);
    File.WriteAllText(proof, source);
    Run(["dotnet", ExtractorPath, "verify", root, "--proof", proof]);

    var constant = Path.Combine(root, "ConstantMeasure.lean");
    var changed = source.Replace(": Nat := state.credits.toNat", ": Nat := 0", StringComparison.Ordinal);
    File.WriteAllText(constant, changed);
    var rejected = Execute(["dotnet", ExtractorPath, "verify", root, "--proof", constant]);
    if (rejected.Code == 0 || !rejected.Output.Contains("Lean could not prove", StringComparison.Ordinal) ||
        File.Exists(Path.Combine(root, "verified.json")))
        throw new InvalidOperationException("The constant countdown measure escaped checking:\n" + rejected.Output);
}
Console.WriteLine("PASS receiver countdown measure and manual obligations for other updates");

static void RequireManualMeasure(string shape, string proof)
{
    var source = File.ReadAllText(proof);
    if (source.Contains("-- not outlined:", StringComparison.Ordinal) || !ReceiverMeasure.IsMatch(source) ||
        !source.Contains("case measure => sorry", StringComparison.Ordinal))
        throw new InvalidOperationException($"Expected an outlined {shape} loop with open measure obligations");
}

partial class Program
{
    [GeneratedRegex(@"^import Extracted\.[^\n]+")]
    private static partial Regex ReceiverImport { get; }

    [GeneratedRegex(@"(def invariant[\s\S]*?: Prop :=) sorry")]
    private static partial Regex ReceiverInvariant { get; }

    [GeneratedRegex(@"(def measure[\s\S]*?: Nat :=) sorry")]
    private static partial Regex ReceiverMeasure { get; }

    [GeneratedRegex(@"case invariant => sorry[^\n]*")]
    private static partial Regex InvariantCase { get; }
}
