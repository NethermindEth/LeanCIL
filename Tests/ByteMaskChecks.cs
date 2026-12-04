using System.Reflection;
using System.Runtime.Intrinsics;
using Mono.Cecil;

partial class Program
{
    static void CheckByteMasks(Program verification)
    {
        verification.EnsureExtractorBuilt();
        var assembly = At("Examples/Assembly/bin/Examples.dll");
        var runtime = Assembly.LoadFile(assembly).GetType("Examples.ByteMasks")!;
        var equal128 = runtime.GetMethod("Equal128")!
            .CreateDelegate<Func<Vector128<byte>, Vector128<byte>, uint>>();
        var equal256 = runtime.GetMethod("Equal256")!
            .CreateDelegate<Func<Vector256<byte>, Vector256<byte>, uint>>();
        var left = Vector256.Create((byte)0x80);
        for (var index = 0; index < Vector256<byte>.Count; index++)
        {
            var right = left.WithElement(index, (byte)0x81);
            var expected = ~(1u << index);
            if (equal256(left, right) != expected ||
                equal128(left.GetLower(), right.GetLower()) != (expected & ushort.MaxValue))
            {
                throw new InvalidDataException($"Host byte comparison mask differs at lane {index}");
            }
        }

        using var metadata = ModuleDefinition.ReadModule(assembly);
        var root = At("artifacts/ByteMasks");
        var pending = new GeneratedQueue(verification, assembly);
        foreach (var width in new[] { 128, 256 })
        {
            var method = metadata.GetType("Examples.ByteMasks").Methods.Single(row => row.Name == $"Equal{width}");
            var output = Path.Combine(root, method.Name);
            Directory.CreateDirectory(output);
            var proof = Path.Combine(output, "Proof.lean");
            File.WriteAllText(proof, $$"""
                import Extracted
                import CIL.SIMD.PackedLanes
                import CIL.Safety.Execution

                /-! The compiled comparison returns one equality bit per input byte. -/

                namespace ExampleProof
                open CIL CIL.Vector CIL.Safety

                /-- The mask identifies every equal byte and clears the unused high bits. -/
                theorem correctness (memory : Safety.Memory) (left right : BitVec {{width}}) :
                    ∃ mask : W32,
                      invoke Extracted.program 6 0 [.scalar (.v{{width}} left), .scalar (.v{{width}} right)]
                        memory = .ok (memory, [.scalar (.i32 mask)]) ∧
                      ∀ index, mask.getLsbD index =
                        (decide (index < {{width / 8}}) && (lane8 left index == lane8 right index)) := by
                  refine ⟨moveMask8 (compareEqualBytes left right), ?_, ?_⟩
                  · with_unfolding_all rfl
                  · intro index
                    by_cases inside : index < {{width / 8}}
                    · simpa only [decide_eq_true inside, Bool.true_and] using
                        getLsbD_moveMask8_compare left right (by decide) inside
                    · rw [getLsbD_moveMask8 (compareEqualBytes left right) (by decide)]
                      simp [inside]
                #print axioms correctness
                end ExampleProof
                """);
            ModelOperandChecks.Append(proof, method, call => call.Name switch
            {
                "Equals" => $".intrinsic (.vector (.eq8 {width})) 2",
                "ExtractMostSignificantBits" => $".intrinsic (.vector (.extractMSB8 {width})) 1",
                _ => null
            });
            pending.Add(new(method.FullName, proof, output, Profile: "scalar"),
                () => Console.WriteLine($"PASS compiled {width}-bit byte equality mask"));
        }
        pending.Flush();
    }
}
