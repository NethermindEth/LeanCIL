using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;

partial class Program
{
    /// <summary>Filled word-array outlines compose class arguments, slot stores, allocation and indexed loops.</summary>
    void WordArrayOutlines()
    {
        var assembly = At("Examples/Assembly/bin/Examples.dll");
        var root = At("artifacts/WordArrayOutlines");
        Directory.CreateDirectory(root);
        foreach (var variant in new[]
            { "Sum", "RefillRead", "RefillReadTyped", "CountAfterDeposit", "CountAfterAllocation",
                "ReadAfterAllocation", "ReadAfterEcho" })
        {
            var name = variant == "RefillReadTyped" ? "RefillRead" : variant;
            var extraction = Path.Combine(root, variant);
            var input = assembly;
            if (variant == "RefillReadTyped")
            {
                using var image = ModuleDefinition.ReadModule(assembly);
                var method = image.GetType("Examples.SampleArrays").Methods.Single(method => method.Name == name);
                var read = method.Body.Instructions.Single(site => site.OpCode.Code == Code.Ldelem_I4);
                read.OpCode = OpCodes.Ldelem_Any;
                read.Operand = image.TypeSystem.Int32;
                input = Path.Combine(root, variant + ".dll");
                image.Write(input);
            }
            var owner = name is "CountAfterDeposit" or "ReadAfterEcho" ? "Account"
                : name.EndsWith("AfterAllocation", StringComparison.Ordinal) ? "Node" : "Samples";
            var indexed = name is "RefillRead" or "ReadAfterEcho";
            var selector = $"SampleArrays::{name}(Examples.{owner},int[]{(indexed ? ",int" : "")})";
            Run(Extract("extract", input, "Examples", selector, extraction));
            var outline = Path.Combine(root, variant + ".lean");
            File.Delete(outline);
            Run(["dotnet", At("Extractor/bin/Nethermind.LeanCIL.dll"), "new-proof", extraction, outline]);
            var source = File.ReadAllText(outline);
            if (source.Contains("-- not outlined:", StringComparison.Ordinal))
                throw new InvalidOperationException($"The {name} word-array composition was not outlined:\n{source}");
            if (name is "RefillRead" or "ReadAfterAllocation" &&
                source.Contains("SpanApart", StringComparison.Ordinal))
                throw new InvalidOperationException($"The {name} outline requires unnecessary byte separation");
            // The loop's outline states the null exclusion itself and leaves the rest of the precondition.
            const string nonNull = "  values1.reference ≠ .null ∧ ";
            source = name == "Sum" ? source.Replace(nonNull + "sorry", nonNull + "True", StringComparison.Ordinal)
                : FillWordArrayDefinition(source, ArrayPrecondition, "True");
            source = FillWordArrayDefinition(source, ArrayPostcondition, name == "Sum"
                ? "result = values1Elements.foldl (· + ·) 0"
                : name == "RefillRead" ? "Samples.Values.Holds final samples values1.reference ∧ " +
                    "values1Elements[index.toNat]? = some result"
                : name == "ReadAfterAllocation" ? "values1Elements[0]? = some result"
                : name == "ReadAfterEcho" ? "values1Elements[index.toNat]? = some result ∧ " +
                    "Account.Limit.Holds final account index"
                : "result = BitVec.ofNat 32 values1.length");
            if (name == "Sum")
            {
                source = FillWordArrayDefinition(source, ArrayInvariant,
                    "state.values.2.toNat ≤ values1Elements.length ∧\n" +
                    "    state.values.1 = (values1Elements.take state.values.2.toNat).foldl (· + ·) 0");
                source = FillWordArrayDefinition(source, ArrayMeasure, "values1Elements.length - state.values.2.toNat");
                source = source.Replace("sorry -- `values1` lies apart from the memory the loop writes",
                    "by simp [footprint]", StringComparison.Ordinal);
                source = source.Replace("case invariant => sorry -- invariant at the first loop head",
                    "case invariant => simp [invariant]", StringComparison.Ordinal);
                source = source.Replace("case invariant => sorry -- invariant again at the loop head", """
                    case invariant =>
                      have small : values1Elements.length < 2 ^ 32 := by omega
                      have next := toNat_succ (count := BitVec.ofNat 32 values1Elements.length)
                        (by simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] using values1Bound)
                      dsimp only [invariant] at holds ⊢
                      refine ⟨by omega, ?_⟩
                      rw [next, List.take_add_one, List.getElem?_eq_getElem values1Bound, List.foldl_append,
                        ← holds.2]
                      simp
                    """.Replace("\n", "\n    ", StringComparison.Ordinal), StringComparison.Ordinal);
                source = source.Replace("case measure => sorry -- measure decreases over this iteration", """
                    case measure =>
                      have small : values1Elements.length < 2 ^ 32 := by omega
                      have next := toNat_succ (count := BitVec.ofNat 32 values1Elements.length)
                        (by simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] using values1Bound)
                      simp only [measure]
                      omega
                    """.Replace("\n", "\n    ", StringComparison.Ordinal), StringComparison.Ordinal);
                source = ArrayReturnGoal.Replace(source, """
                    dsimp only [invariant] at holds
                          simp (disch := omega) only [BitVec.toInt_eq_toNat_of_lt, toInt_ofNat_of_lt] at guard
                          simp only [Postcondition, holds.2]
                          rw [List.take_of_length_le (by omega)]
                          exact ⟨exitConfined, rfl⟩
                    """);
            }
            else if (name == "RefillRead")
                source = source.Replace("sorry -- Postcondition of the returned value, with `held1` the stored fields",
                    "exact ⟨values1Reference ▸ held1, by simp⟩",
                    StringComparison.Ordinal);
            else if (name == "ReadAfterEcho")
                source = source.Replace("sorry -- Postcondition of the returned value, with `held1` the stored fields",
                    "exact ⟨by simp [numericOfWidth, BitVec.ofNat_toNat], held1⟩", StringComparison.Ordinal);
            else
                source = ArrayValueGoal.Replace(source,
                    name == "ReadAfterAllocation"
                        ? "simp [Postcondition, numericOfWidth, BitVec.ofNat_toNat]" : "simp [Postcondition]");
            if (UnquotedSorry.IsMatch(source))
                throw new InvalidOperationException($"The filled {name} proof has an unfilled obligation:\n{source}");
            var proof = Path.Combine(root, variant + "Filled.lean");
            File.WriteAllText(proof, source);
            VerifyWordArrayOutline(extraction, proof, expected: true);
            if (name.StartsWith("Count", StringComparison.Ordinal)) continue;
            if (name == "RefillRead")
            {
                var mismatched = Path.Combine(root, variant + "WrongElement.lean");
                File.WriteAllText(mismatched, source.Replace("WholeArray initial .signed32",
                    "WholeArray initial .unsigned32", StringComparison.Ordinal));
                VerifyWordArrayOutline(extraction, mismatched, expected: false);
                if (variant == "RefillReadTyped") continue;
            }

            // The same theorem must reject subtraction in the sum or a changed index after the field store.
            var changed = Path.Combine(root, name + "Changed.dll");
            using (var module = ModuleDefinition.ReadModule(assembly))
            {
                var target = name == "ReadAfterEcho" ? "RecordIndex" : name;
                var method = module.GetType("Examples.SampleArrays").Methods.Single(method => method.Name == target);
                if (name == "Sum")
                    method.Body.Instructions.First(instruction => instruction.OpCode == OpCodes.Add)
                        .OpCode = OpCodes.Sub;
                else
                {
                    var load = method.Body.Instructions.Single(instruction => instruction.OpCode ==
                        (name == "ReadAfterEcho" ? OpCodes.Ret : OpCodes.Ldelem_I4));
                    var il = method.Body.GetILProcessor();
                    il.InsertBefore(load, Instruction.Create(OpCodes.Ldc_I4_1));
                    il.InsertBefore(load, Instruction.Create(OpCodes.Add));
                }
                module.Write(changed);
            }
            var rejected = Path.Combine(root, name + "Changed");
            Run(Extract("extract", changed, "Examples", selector, rejected));
            VerifyWordArrayOutline(rejected, proof, expected: false);
        }
        Console.WriteLine("PASS class/word-array outlines verify indexed sums, slot-store reads and allocation " +
            "followed by element reads; changed addition and changed indexes are rejected");
    }

    const string ArrayDefinitionHole = @"\b[\s\S]*?: (?:Prop|Nat) := )sorry";

    [GeneratedRegex(@"(def Precondition" + ArrayDefinitionHole)]
    private static partial Regex ArrayPrecondition { get; }

    [GeneratedRegex(@"(def Postcondition" + ArrayDefinitionHole)]
    private static partial Regex ArrayPostcondition { get; }

    [GeneratedRegex(@"(def invariant" + ArrayDefinitionHole)]
    private static partial Regex ArrayInvariant { get; }

    [GeneratedRegex(@"(def measure" + ArrayDefinitionHole)]
    private static partial Regex ArrayMeasure { get; }

    [GeneratedRegex(@"sorry -- Postcondition at the return at [^\n]+")]
    private static partial Regex ArrayReturnGoal { get; }

    [GeneratedRegex(@"sorry -- Postcondition of the returned value[^\n]*")]
    private static partial Regex ArrayValueGoal { get; }

    static string FillWordArrayDefinition(string source, Regex definition, string body) =>
        definition.Replace(source, match => match.Groups[1].Value + body);

    static void VerifyWordArrayOutline(string extraction, string proof, bool expected)
    {
        var result = Execute(["dotnet", At("Extractor/bin/Nethermind.LeanCIL.dll"), "verify", extraction,
            "--proof", proof]);
        if ((result.Code == 0) != expected ||
            expected && !result.Stdout.StartsWith("Verified:", StringComparison.Ordinal) ||
            !expected && !result.Output.Contains("Stage: proof checking", StringComparison.Ordinal))
            throw new InvalidOperationException(
                $"Unexpected outline verification result for {proof}:\n{result.Output}");
    }
}
