using System.Reflection;
using Mono.Cecil;

partial class Program
{
    static void CheckVectorCounts(Program verification)
    {
        verification.EnsureExtractorBuilt();
        var assembly = At("Examples/Assembly/bin/Examples.dll");
        using var metadata = ModuleDefinition.ReadModule(assembly);
        var methods = metadata.GetType("Examples.VectorCounts").Methods.ToDictionary(method => method.Name);
        var runtime = Assembly.LoadFile(assembly).GetType("Examples.VectorCounts")!;
        var root = At("artifacts/VectorCounts");
        var expected = new (string Name, int Count)[]
        {
            ("Byte128", 16), ("Int32128", 4), ("UInt32128", 4), ("Int64128", 2), ("UInt64128", 2),
            ("Byte256", 32), ("Int32256", 8), ("UInt32256", 8), ("Int64256", 4), ("UInt64256", 4)
        };
        foreach (var (name, count) in expected)
        {
            if ((int)runtime.GetMethod(name)!.Invoke(null, null)! != count)
            {
                throw new InvalidOperationException($"Host vector count differs for {name}");
            }
        }

        CheckVectorCountSignatures(methods["Byte128"]);
        foreach (var profile in new[] { "scalar", "x64-sse42", "x64-v3", "arm64-advsimd" })
        {
            var pending = new GeneratedQueue(verification, assembly);
            var operands = new GeneratedEvidence(Path.Combine(root, profile, "Operands"));
            ExtractBatch("extract", "Examples", expected.Select(example =>
                new GeneratedExtraction(assembly, methods[example.Name].FullName,
                    Path.Combine(root, profile, example.Name), profile)));
            foreach (var (name, count) in expected)
            {
                var method = methods[name];
                var output = Path.Combine(root, profile, name);
                var operandProof = Path.Combine(output, "Operand.lean");
                File.Copy(Path.Combine(output, "Extracted.lean"), operandProof, true);
                ModelOperandChecks.Append(operandProof, method, _ => $".constant {count}");
                operands.Add(operandProof, $"PASS exact vector count operand: {name} [{profile}]");
                var proof = Path.Combine(output, "Proof.lean");
                File.WriteAllText(proof, $$"""
                    import Extracted
                    import CIL.Safety.Execution

                    /-! The compiled getter returns its lane count without changing caller memory. -/

                    namespace ExampleProof
                    /-- The fixed-width getter returns the host-observed count and preserves caller memory. -/
                    theorem correctness (memory : CIL.Safety.Memory) :
                        CIL.Safety.invoke Extracted.program 3 0 [] memory =
                          .ok (memory.enterActivation, [.scalar (.i32 {{count}})]) := by
                      with_unfolding_all rfl
                    #print axioms correctness
                    end ExampleProof
                    """);
                pending.Add(new(method.FullName, proof, output, Profile: profile),
                    () => Console.WriteLine($"PASS compiled vector count: {name} [{profile}]"));
            }
            operands.Check();
            pending.Flush();
        }

        foreach (var name in new[] { "Boolean128", "Double128", "Native128", "Byte64", "Byte512" })
        {
            var output = Path.Combine(root, "Rejected", name);
            Directory.CreateDirectory(output);
            var extracted = Path.Combine(output, "Extracted.lean");
            File.Delete(extracted);
            var rejected = Execute(Extract("extract", assembly, "Examples", methods[name].FullName, output, "scalar"));
            if (rejected.Code == 0 || File.Exists(extracted) ||
                !rejected.Output.Contains("Rejected external call:", StringComparison.Ordinal))
            {
                throw new InvalidOperationException($"Unsupported vector count admitted: {name}: {rejected.Output}");
            }
        }
        Console.WriteLine("PASS unsupported vector count types, widths and signatures rejected");
    }

    static void CheckVectorCountSignatures(MethodDefinition fixture)
    {
        var extractor = Assembly.Load(File.ReadAllBytes(ExtractorPath));
        using var metadata = new PinnedMetadata(extractor, fixture.Module.FileName);
        var method = metadata.Module.GetType(fixture.DeclaringType.FullName).Methods
            .Single(candidate => candidate.Name == fixture.Name);
        var flags = BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic;
        var admits = extractor.GetType("Nethermind.LeanCIL.RuntimeModels", true)!.GetMethod("CallModel", flags)!;
        var select = extractor.GetType("Nethermind.LeanCIL.FeatureProfile", true)!.GetMethod("Select", flags)!;
        var profile = select.Invoke(null, ["scalar"]);
        var original = method.Body.Instructions.Select(instruction => instruction.Operand)
            .OfType<MethodReference>().Single();
        var mutations = new (string Name, Action<MethodReference> Change)[]
        {
            ("instance", call => call.HasThis = true),
            ("explicit this", call => call.ExplicitThis = true),
            ("vararg", call => call.CallingConvention = MethodCallingConvention.VarArg),
            ("return type", call => call.ReturnType = method.Module.TypeSystem.UInt32),
            ("parameter", call => call.Parameters.Add(new ParameterDefinition(method.Module.TypeSystem.Int32))),
            ("generic method", call => call.GenericParameters.Add(new GenericParameter("T", call))),
            ("name", call => call.Name = "Count"),
            ("foreign scope", call =>
            {
                var scope = method.Module.AssemblyReferences.Single(reference => reference.Name == "System.Runtime");
                var owner = new TypeReference("System.Runtime.Intrinsics", "Vector128`1", method.Module, scope, true);
                var closed = new GenericInstanceType(owner);
                closed.GenericArguments.Add(method.Module.TypeSystem.Byte);
                call.DeclaringType = closed;
            })
        };
        if (!(bool)admits.Invoke(null, [original, profile])!)
        {
            throw new InvalidOperationException("The unmodified vector count must be admitted");
        }
        foreach (var (name, change) in mutations)
        {
            var altered = new MethodReference(original.Name, original.ReturnType, original.DeclaringType);
            change(altered);
            if ((bool)admits.Invoke(null, [altered, profile])!)
            {
                throw new InvalidOperationException($"Malformed vector count admitted: {name}");
            }
        }
    }
}
