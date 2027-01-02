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
            Run(["dotnet", ExtractorPath, "new-proof", extraction, outline]);
            var source = File.ReadAllText(outline);
            if (source.Contains("-- not outlined:", StringComparison.Ordinal))
                throw new InvalidOperationException($"The {name} word-array composition was not outlined:\n{source}");
            if (name == "Sum" && (source.Contains("case invariant => sorry", StringComparison.Ordinal) ||
                source.Contains("case measure => sorry", StringComparison.Ordinal)))
                throw new InvalidOperationException("Expected an inferred sum and termination measure:\n" + source);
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
                source = ArrayReturnGoal.Replace(source, "exact ⟨exitConfined, holds.2⟩");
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
            if (name == "Sum")
            {
                RequireManualSum(rejected);
                foreach (var edit in new[] { "Nonzero", "Stride", "Inclusive" })
                {
                    using var module = ModuleDefinition.ReadModule(assembly);
                    var method = module.GetType("Examples.SampleArrays").Methods.Single(target => target.Name == name);
                    var code = method.Body.Instructions;
                    if (edit == "Nonzero")
                        code.First(site => site.OpCode == OpCodes.Ldc_I4_0).OpCode = OpCodes.Ldc_I4_1;
                    if (edit == "Stride")
                        code.Single(site => site.OpCode == OpCodes.Ldc_I4_1).OpCode = OpCodes.Ldc_I4_2;
                    if (edit == "Inclusive")
                        code.Single(site => site.OpCode == OpCodes.Blt_S).OpCode = OpCodes.Ble_S;
                    var output = Path.Combine(root, edit);
                    module.Write(output + ".dll");
                    Run(Extract("extract", output + ".dll", "Examples", selector, output));
                    RequireManualSum(output);
                }
            }
        }
        Console.WriteLine("PASS class/word-array outlines verify indexed sums, slot-store reads and allocation " +
            "followed by element reads; changed addition and changed indexes are rejected");
    }

    static void RequireManualSum(string extraction)
    {
        var outline = extraction + ".lean";
        File.Delete(outline);
        Run(["dotnet", ExtractorPath, "new-proof", extraction, outline]);
        var draft = File.ReadAllText(outline);
        if (draft.Contains("-- not outlined:", StringComparison.Ordinal) ||
            !draft.Contains("case invariant => sorry", StringComparison.Ordinal) ||
            !draft.Contains("case measure => sorry", StringComparison.Ordinal))
            throw new InvalidOperationException($"Expected manual obligations for {extraction}:\n{draft}");
    }

    const string ArrayDefinitionHole = @"\b[\s\S]*?: (?:Prop|Nat) := )sorry";

    [GeneratedRegex(@"(def Precondition" + ArrayDefinitionHole)]
    private static partial Regex ArrayPrecondition { get; }

    [GeneratedRegex(@"(def Postcondition" + ArrayDefinitionHole)]
    private static partial Regex ArrayPostcondition { get; }

    [GeneratedRegex(@"sorry -- Postcondition at the return at [^\n]+")]
    private static partial Regex ArrayReturnGoal { get; }

    [GeneratedRegex(@"sorry -- Postcondition of the returned value[^\n]*")]
    private static partial Regex ArrayValueGoal { get; }

    static string FillWordArrayDefinition(string source, Regex definition, string body) =>
        definition.Replace(source, match => match.Groups[1].Value + body);

    static void VerifyWordArrayOutline(string extraction, string proof, bool expected)
    {
        var result = Execute(["dotnet", ExtractorPath, "verify", extraction,
            "--proof", proof]);
        if ((result.Code == 0) != expected ||
            expected && !result.Stdout.StartsWith("Verified:", StringComparison.Ordinal) ||
            !expected && !result.Output.Contains("Stage: proof checking", StringComparison.Ordinal))
            throw new InvalidOperationException(
                $"Unexpected outline verification result for {proof}:\n{result.Output}");
    }
}
