using System.Reflection;
using System.Runtime.Intrinsics;
using Mono.Cecil;

partial class Program
{
    // Rotated across the lanes, these pairs give every lane wrapped products and operands with the top bit set.
    // They include products that wrap to zero and the largest product that does not wrap.
    static readonly (ulong Left, ulong Right)[] ProductPairs =
    [
        (ulong.MaxValue, ulong.MaxValue),
        (0x8000_0000_0000_0001UL, 0xC000_0000_0000_0003UL),
        (0x8000_0000_0000_0000UL, 2),
        (0x1_0000_0000UL, 0x1_0000_0000UL),
        (0x1_0000_0001UL, 0xFFFF_FFFFUL),
        (0xFFFF_FFFFUL, 0xFFFF_FFFFUL),
        (0xDEAD_BEEF_CAFE_BABEUL, 0x0123_4567_89AB_CDEFUL)
    ];

    const int RandomProductCases = 5;

    static void CheckVectorProducts(Program verification)
    {
        verification.EnsureExtractorBuilt();
        var assembly = At("Examples/Assembly/bin/Examples.dll");
        using var metadata = ModuleDefinition.ReadModule(assembly);
        var methods = metadata.GetType("Examples.VectorProducts").Methods.ToDictionary(method => method.Name);
        var runtime = Assembly.LoadFile(assembly).GetType("Examples.VectorProducts")!;
        var root = At("artifacts/VectorProducts");
        var pending = new GeneratedQueue(verification, assembly);
        foreach (var (width, lanes) in new[] { (128, 2), (256, 4) })
        {
            var method = methods[$"Multiply{width}"];
            var cases = ProductCases(lanes);
            var observed = HostProducts(runtime.GetMethod(method.Name)!, width, cases);
            RequireProductCoverage(cases, observed, lanes);
            var output = Path.Combine(root, method.Name);
            Directory.CreateDirectory(output);
            var proof = Path.Combine(output, "Proof.lean");
            File.WriteAllText(proof, ProductProof(width, lanes, cases, observed));
            ModelOperandChecks.Append(proof, method,
                call => call.Name == "op_Multiply" ? $".intrinsic (.vector (.mul64 {width})) 2" : null);
            pending.Add(new(method.FullName, proof, output, Profile: "scalar"),
                () => Console.WriteLine($"PASS {method.Name} wraps every lane product and matches the host " +
                    $"on {cases.Length} inputs"));
        }
        pending.Flush();
        RejectUnmodeledProducts(assembly, methods, root);
        RejectForgedProduct(methods["Multiply256"], root);
    }

    // The pairs rotated through every lane, then seeded random operands.
    static (ulong[] Left, ulong[] Right)[] ProductCases(int lanes)
    {
        var random = new Random(0x6d756c);
        ulong Word()
        {
            var bytes = new byte[sizeof(ulong)];
            random.NextBytes(bytes);
            return BitConverter.ToUInt64(bytes);
        }
        var rotated = Enumerable.Range(0, ProductPairs.Length).Select(shift =>
        {
            var pairs = Enumerable.Range(0, lanes).Select(lane => ProductPairs[(shift + lane) % ProductPairs.Length])
                .ToArray();
            return (pairs.Select(pair => pair.Left).ToArray(), pairs.Select(pair => pair.Right).ToArray());
        });
        var seeded = Enumerable.Range(0, RandomProductCases).Select(_ =>
            (Enumerable.Range(0, lanes).Select(_ => Word()).ToArray(),
                Enumerable.Range(0, lanes).Select(_ => Word()).ToArray()));
        return [.. rotated, .. seeded];
    }

    // The compiled method's products on the host runtime, one ulong per lane.
    static ulong[][] HostProducts(MethodInfo method, int width, (ulong[] Left, ulong[] Right)[] cases) =>
        cases.Select(input =>
        {
            var result = new ulong[input.Left.Length];
            if (width == 128)
            {
                method.CreateDelegate<Func<Vector128<ulong>, Vector128<ulong>, Vector128<ulong>>>()(
                    Vector128.Create(input.Left), Vector128.Create(input.Right)).CopyTo(result);
            }
            else
            {
                method.CreateDelegate<Func<Vector256<ulong>, Vector256<ulong>, Vector256<ulong>>>()(
                    Vector256.Create(input.Left), Vector256.Create(input.Right)).CopyTo(result);
            }
            return result;
        }).ToArray();

    // The runtime wraps each lane product, and on every lane the cases separate the model from wrong products.
    static void RequireProductCoverage((ulong[] Left, ulong[] Right)[] cases, ulong[][] observed, int lanes)
    {
        var mutants = new (string Name, Func<ulong, ulong, ulong> Product)[]
        {
            ("high half", (left, right) => Math.BigMul(left, right, out _)),
            ("even 32-bit product", (left, right) => (left & uint.MaxValue) * (right & uint.MaxValue)),
            ("saturating product", (left, right) =>
                Math.BigMul(left, right, out var low) == 0 ? low : ulong.MaxValue)
        };
        for (var lane = 0; lane < lanes; lane++)
        {
            for (var index = 0; index < cases.Length; index++)
            {
                if (observed[index][lane] != unchecked(cases[index].Left[lane] * cases[index].Right[lane]))
                {
                    throw new InvalidOperationException($"Host product is not the wrapped product in lane {lane}");
                }
            }
            var current = lane;
            bool Any(Func<ulong, ulong, int, bool> property) =>
                cases.Index().Any(item => property(item.Item.Left[current], item.Item.Right[current], item.Index));
            if (!Any((left, right, _) => Math.BigMul(left, right, out var low) != 0) ||
                !Any((left, right, _) => (left & right) >> 63 == 1))
            {
                throw new InvalidOperationException($"Lane {lane} lacks a wrapped product or top-bit operands");
            }
            foreach (var (name, product) in mutants)
            {
                if (!Any((left, right, index) => product(left, right) != observed[index][current]))
                {
                    throw new InvalidOperationException($"Lane {lane} cases do not reject the {name} mutant");
                }
            }
        }
    }

    static string ProductProof(int width, int lanes, (ulong[] Left, ulong[] Right)[] cases, ulong[][] observed)
    {
        string Bits(ulong[] words) =>
            "0x" + string.Concat(words.Reverse().Select(word => word.ToString("X16")));
        var claims = cases.Select((input, index) =>
            $"(invoke Extracted.program 8 0 [.scalar (.v{width} {Bits(input.Left)}), " +
            $".scalar (.v{width} {Bits(input.Right)})] Memory.empty).map Prod.snd =\n" +
            $"      .ok [.scalar (.v{width} {Bits(observed[index])})]").ToArray();
        return $$"""
            import Extracted
            import CIL.SIMD.PackedLanes
            import CIL.Safety.Execution

            /-! The compiled portable `ulong` product on every input and on the host runtime's results. -/

            namespace ExampleProof
            open CIL CIL.Vector CIL.Safety

            /-- Each result lane is the product of the input lanes modulo `2^64`. -/
            theorem correctness (memory : Safety.Memory) (left right : V{{width}}) :
                ∃ result : V{{width}},
                  invoke Extracted.program 8 0 [.scalar (.v{{width}} left), .scalar (.v{{width}} right)] memory =
                    .ok (memory.enterActivation, [.scalar (.v{{width}} result)]) ∧
                  ∀ index, index < {{lanes}} →
                    (lane64 result index).toNat =
                      (lane64 left index).toNat * (lane64 right index).toNat % 2 ^ 64 := by
              refine ⟨zip{{width}} (· * ·) left right, ?_, ?_⟩
              · rfl
              · intro index lane
                rw [lane64_zip{{width}} _ _ _ lane]
                exact BitVec.toNat_mul _ _
            #print axioms correctness

            /-- The host runtime's products of the same operands. -/
            theorem host_products :
                {{string.Join(" ∧\n    ", claims)}} := by
              exact ⟨{{string.Join(", ", claims.Select(_ => "by rfl"))}}⟩
            #print axioms host_products

            end ExampleProof
            """;
    }

    // Other element types and the vector-by-scalar overload reach op_Multiply without a model.
    static void RejectUnmodeledProducts(string assembly, Dictionary<string, MethodDefinition> methods, string root)
    {
        foreach (var name in new[] { "RejectedUInt32Product", "RejectedInt64Product", "RejectedScalarProduct" })
        {
            var output = Path.Combine(root, name);
            Directory.CreateDirectory(output);
            File.Delete(Path.Combine(output, "Extracted.lean"));
            var rejected = Execute(Extract("extract", assembly, "Examples", methods[name].FullName, output));
            if (rejected.Code == 0 || File.Exists(Path.Combine(output, "Extracted.lean")) ||
                !rejected.Output.Contains("Rejected external call", StringComparison.Ordinal) ||
                !rejected.Output.Contains("::op_Multiply(", StringComparison.Ordinal))
            {
                throw new InvalidOperationException($"{name} was admitted: {rejected.Output}");
            }
            Console.WriteLine($"PASS {name} rejected at op_Multiply");
        }
    }

    // Forged evidence cannot replace the product with the sum of the same vectors.
    static void RejectForgedProduct(MethodDefinition method, string root)
    {
        var pc = method.Body.Instructions.Index().Single(item =>
            item.Item.Operand is MethodReference reference && reference.Name == "op_Multiply").Index;
        var source = File.ReadAllText(Path.Combine(root, method.Name, "Extracted.lean"));
        var output = Path.Combine(root, "RejectedProduct");
        Directory.CreateDirectory(output);
        var path = Path.Combine(output, $"{method.Name}-add.lean");
        File.WriteAllText(path, "import Tests.Support.IntrinsicMethods\n" +
            ForgeModelEmission(source, pc, ".call Tests.IntrinsicMethods.portableAdd"));
        var rejected = new RejectedEvidence(output);
        rejected.Add(path, $"PASS {method.Name} rejects a forged sum", "Extraction.RuntimeModelsAgree", "is false");
        BuildLeanTestLibraries("Checking the forged vector sum", "+Tests.Support.IntrinsicMethods");
        rejected.Check(FixtureLeanPath());
    }
}
