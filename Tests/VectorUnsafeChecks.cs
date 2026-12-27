using System.Numerics;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;
using System.Text;
using Mono.Cecil;

partial class Program
{
    delegate Vector128<T> Load128<T>(ref T source) where T : unmanaged;
    delegate Vector128<T> Load128At<T>(ref T source, nuint offset) where T : unmanaged;
    delegate Vector256<T> Load256<T>(ref T source) where T : unmanaged;
    delegate Vector256<T> Load256At<T>(ref T source, nuint offset) where T : unmanaged;
    delegate void Store128<T>(Vector128<T> source, ref T destination) where T : unmanaged;
    delegate void Store128At<T>(Vector128<T> source, ref T destination, nuint offset) where T : unmanaged;
    delegate void Store256<T>(Vector256<T> source, ref T destination) where T : unmanaged;
    delegate void Store256At<T>(Vector256<T> source, ref T destination, nuint offset) where T : unmanaged;
    delegate void WordLoop(Span<uint> words);

    const int TransferFuel = 8;

    // Nine words take two vector iterations, at element offsets zero and four, and one scalar step.
    const int LoopStart = 4;
    const int LoopWords = 9;
    const int LoopFuel = 256;

    readonly record struct TransferCase(int Reference, ulong Offset, int Destination);
    readonly record struct VectorElement(string Name, Type Type, int Size);

    static readonly VectorElement[] VectorElements =
    [
        new("Byte", typeof(byte), 1), new("Int32", typeof(int), 4), new("UInt32", typeof(uint), 4),
        new("Int64", typeof(long), 8), new("UInt64", typeof(ulong), 8)
    ];

    static TransferCase[] TransferCases(int size, bool offset) => !offset ?
        [new(size, 0, size), new(size + 1, 0, size + 1)] :
        size == 1 ? [new(0, 3, 3), new(1, 0, 1), new(1, ulong.MaxValue, 0)] :
        [new(0, 3, 3 * size), new(1, 0, 1), new(1, 1, size + 1),
            new(size, ulong.MaxValue, 0), new(0, ulong.MaxValue / (ulong)size + 2, size)];

    // An odd step keeps the caller's bytes distinct, so a transfer at the wrong address changes the result.
    const int CallerBytes = 96;
    const int ByteStep = 37;
    const int ByteBias = 11;

    static byte[] TransferInput() =>
        Enumerable.Range(0, CallerBytes).Select(index => (byte)(index * ByteStep + ByteBias)).ToArray();
    static byte[] TransferPayload(int width) =>
        Enumerable.Range(0, width / 8).Select(index => (byte)(255 - index * 7)).ToArray();

    static void CheckVectorUnsafe(Program verification)
    {
        verification.EnsureExtractorBuilt();
        Run(["lake", "build", "Tests.VectorUnsafe"], verification.CheckoutPackage());
        var assembly = At("Examples/Assembly/bin/Examples.dll");
        using var metadata = ModuleDefinition.ReadModule(assembly);
        var methods = metadata.GetType("Examples.VectorUnsafe").Methods.ToDictionary(method => method.Name);
        var runtime = Assembly.LoadFile(assembly).GetType("Examples.VectorUnsafe")!;
        var root = At("artifacts/VectorUnsafe");
        var host = typeof(Program).GetMethod(nameof(CheckTransferHost), BindingFlags.Static | BindingFlags.NonPublic)!;
        foreach (var element in VectorElements)
        {
            host.MakeGenericMethod(element.Type).Invoke(null, [runtime, element]);
        }
        CheckTransferSignatures(methods["Load256UInt64At"]);
        CheckTransferSignatures(methods["Store256UInt64At"]);
        CheckTransferProfiles(verification, assembly, methods, root);
        CheckComplementLoop(verification, assembly, methods["Complement"], runtime, root);
        CheckRejectedTransfers(assembly, methods.Values, root);
    }

    static void CheckComplementLoop(Program verification, string assembly, MethodDefinition method, Type runtime,
        string root)
    {
        var length = LoopWords * sizeof(uint);
        var expected = TransferInput();
        foreach (ref var value in expected.AsSpan(LoopStart, length))
        {
            value = (byte)~value;
        }
        var bytes = TransferInput();
        runtime.GetMethod(method.Name)!.CreateDelegate<WordLoop>()(
            MemoryMarshal.Cast<byte, uint>(bytes.AsSpan(LoopStart, length)));
        if (!bytes.AsSpan().SequenceEqual(expected))
        {
            throw new InvalidOperationException($"Host loop differs: {method.Name}");
        }
        var output = Path.Combine(root, "scalar", method.Name);
        Directory.CreateDirectory(output);
        var proof = Path.Combine(output, "Proof.lean");
        File.WriteAllText(proof, LoopProof(expected));
        var pending = new GeneratedQueue(verification, assembly);
        pending.Add(new(method.FullName, proof, output, Profile: "scalar"),
            () => Console.WriteLine($"PASS compiled vector transfer loop matches the host: {method.Name}"));
        pending.Flush();
    }

    static void CheckTransferProfiles(Program verification, string assembly,
        IReadOnlyDictionary<string, MethodDefinition> methods, string root)
    {
        foreach (var element in VectorElements)
        {
            var cases = (from width in new[] { 128, 256 }
                         from store in new[] { false, true }
                         from offset in new[] { false, true }
                         let name = TransferName(width, element.Name, store, offset)
                         let model = $".memory (.vectorUnsafe .vector{width} {element.Size} " +
                             $"{store.ToString().ToLowerInvariant()} {offset.ToString().ToLowerInvariant()})"
                         select (Width: width, Store: store, Offset: offset, Name: name, Model: model)).ToArray();

            // The scalar execution proof and its operand witnesses share one checked extraction.
            var pending = new GeneratedQueue(verification, assembly);
            foreach (var (width, store, offset, name, model) in cases)
            {
                var output = Path.Combine(root, "scalar", name);
                Directory.CreateDirectory(output);
                var proof = Path.Combine(output, "Proof.lean");
                File.WriteAllText(proof, TransferProof(width, element.Size, store, offset));
                ModelOperandChecks.Append(proof, methods[name], _ => model);
                pending.Add(new(methods[name].FullName, proof, output, Profile: "scalar"), () =>
                {
                    Console.WriteLine($"PASS exact vector transfer operand: {name} [scalar]");
                    Console.WriteLine($"PASS compiled vector transfer: {name}");
                });
            }
            pending.Flush();

            // Other profiles check only the extracted operands. Replay each profile independently.
            foreach (var profile in new[] { "x64-sse42", "x64-v3", "arm64-advsimd" })
            {
                var operands = new GeneratedEvidence(Path.Combine(root, profile, element.Name, "Operands"));
                ExtractBatch("extract", "Examples", cases.Select(item => new GeneratedExtraction(assembly,
                    methods[item.Name].FullName, Path.Combine(root, profile, item.Name), profile)));
                foreach (var item in cases)
                {
                    var output = Path.Combine(root, profile, item.Name);
                    var proof = Path.Combine(output, "Operand.lean");
                    File.Copy(Path.Combine(output, "Extracted.lean"), proof, true);
                    ModelOperandChecks.Append(proof, methods[item.Name], _ => item.Model);
                    operands.Add(proof, $"PASS exact vector transfer operand: {item.Name} [{profile}]");
                }
                operands.Check();
            }
        }
    }

    static void CheckRejectedTransfers(string assembly, IEnumerable<MethodDefinition> methods, string root)
    {
        foreach (var method in methods.Where(method => method.Name.StartsWith("Rejected")))
        {
            var output = Path.Combine(root, "Rejected", method.Name);
            Directory.CreateDirectory(output);
            var extracted = Path.Combine(output, "Extracted.lean");
            File.Delete(extracted);
            var rejected = Execute(Extract("extract", assembly, "Examples", method.FullName, output, "scalar"));
            var refusesTransfer = rejected.Output.Contains("Rejected external call:", StringComparison.Ordinal) &&
                rejected.Output.Contains("::LoadUnsafe<", StringComparison.Ordinal);
            if (rejected.Code == 0 || File.Exists(extracted) || !refusesTransfer)
            {
                throw new InvalidOperationException(
                    $"Expected the transfer call to be rejected: {method.Name}: {rejected.Output}");
            }
        }
        Console.WriteLine("PASS unsupported vector transfer types and widths rejected");
    }

    static string TransferName(int width, string element, bool store, bool offset) =>
        $"{(store ? "Store" : "Load")}{width}{element}{(offset ? "At" : "")}";

    static void CheckTransferSignatures(MethodDefinition fixture)
    {
        var extractor = Assembly.Load(File.ReadAllBytes(ExtractorPath));
        var flags = BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic;
        var admits = extractor.GetType("Nethermind.LeanCIL.RuntimeModels", true)!.GetMethod("CallModel", flags)!;
        var select = extractor.GetType("Nethermind.LeanCIL.FeatureProfile", true)!.GetMethod("Select", flags)!;
        var profile = select.Invoke(null, ["scalar"]);
        var mutations = new (string Name, Action<GenericInstanceMethod, ModuleDefinition> Change)[]
        {
            ("instance", (call, _) => call.ElementMethod.HasThis = true),
            ("explicit this", (call, _) => call.ElementMethod.ExplicitThis = true),
            ("vararg", (call, _) => call.ElementMethod.CallingConvention = MethodCallingConvention.VarArg),
            ("return", (call, module) => call.ElementMethod.ReturnType = module.TypeSystem.UInt32),
            ("signed offset", (call, module) =>
                call.ElementMethod.Parameters[^1].ParameterType = module.TypeSystem.IntPtr),
            ("extra parameter", (call, module) =>
                call.ElementMethod.Parameters.Add(new ParameterDefinition(module.TypeSystem.UInt32))),
            ("unsupported element", (call, module) => call.GenericArguments[0] = module.TypeSystem.Double),
            ("foreign scope", (call, module) => call.ElementMethod.DeclaringType =
                new TypeReference("System.Runtime.Intrinsics", "Vector256", module,
                    module.AssemblyReferences.Single(reference => reference.Name == "System.Runtime")))
        };
        foreach (var (name, change) in mutations)
        {
            using var metadata = new PinnedMetadata(extractor, fixture.Module.FileName);
            var method = metadata.Module.GetType(fixture.DeclaringType.FullName).Methods
                .Single(candidate => candidate.Name == fixture.Name);
            var call = method.Body.Instructions.Select(instruction => instruction.Operand)
                .OfType<GenericInstanceMethod>().Single();
            if (!(bool)admits.Invoke(null, [call, profile])!)
            {
                throw new InvalidOperationException($"Original transfer rejected: {fixture.Name}");
            }
            change(call, metadata.Module);
            if ((bool)admits.Invoke(null, [call, profile])!)
            {
                throw new InvalidOperationException($"Malformed transfer admitted: {fixture.Name}, {name}");
            }
        }
    }

    static void CheckTransferHost<T>(Type runtime, VectorElement element) where T : unmanaged
    {
        foreach (var width in new[] { 128, 256 })
        {
            foreach (var store in new[] { false, true })
            {
                foreach (var offset in new[] { false, true })
                {
                    var name = TransferName(width, element.Name, store, offset);
                    var method = runtime.GetMethod(name)!;
                    foreach (var sample in TransferCases(element.Size, offset))
                    {
                        var bytes = TransferInput();
                        var expected = bytes.ToArray();
                        var payload = TransferPayload(width);
                        var actual = new byte[width / 8];
                        ref var reference = ref Unsafe.As<byte, T>(ref bytes[sample.Reference]);
                        if (store)
                        {
                            payload.CopyTo(expected, sample.Destination);
                            if (width == 128)
                            {
                                var vector = MemoryMarshal.Read<Vector128<T>>(payload);
                                if (offset)
                                {
                                    method.CreateDelegate<Store128At<T>>()(
                                        vector, ref reference, (nuint)sample.Offset);
                                }
                                else
                                {
                                    method.CreateDelegate<Store128<T>>()(vector, ref reference);
                                }
                            }
                            else
                            {
                                var vector = MemoryMarshal.Read<Vector256<T>>(payload);
                                if (offset)
                                {
                                    method.CreateDelegate<Store256At<T>>()(
                                        vector, ref reference, (nuint)sample.Offset);
                                }
                                else
                                {
                                    method.CreateDelegate<Store256<T>>()(vector, ref reference);
                                }
                            }
                        }
                        else
                        {
                            if (width == 128)
                            {
                                var vector = offset
                                    ? method.CreateDelegate<Load128At<T>>()(ref reference, (nuint)sample.Offset)
                                    : method.CreateDelegate<Load128<T>>()(ref reference);
                                MemoryMarshal.Write(actual, in vector);
                            }
                            else
                            {
                                var vector = offset
                                    ? method.CreateDelegate<Load256At<T>>()(ref reference, (nuint)sample.Offset)
                                    : method.CreateDelegate<Load256<T>>()(ref reference);
                                MemoryMarshal.Write(actual, in vector);
                            }
                            if (!actual.AsSpan().SequenceEqual(expected.AsSpan(sample.Destination, width / 8)))
                            {
                                throw new InvalidOperationException($"Host load differs: {name}, {sample}");
                            }
                        }
                        if (!bytes.AsSpan().SequenceEqual(expected))
                        {
                            throw new InvalidOperationException($"Host memory differs: {name}, {sample}");
                        }
                    }
                }
            }
        }
        Console.WriteLine($"PASS host vector transfers, unaligned references and native wrapping: {element.Name}");
    }

    // Opens a compiled proof over one caller allocation whose bytes are TransferInput.
    static string TransferProofHeader(string summary) => $$"""
        import Extracted
        import CIL.Safety.Execution

        /-! {{summary}} -/

        namespace ExampleProof
        open CIL CIL.Safety
        private def memory : Safety.Memory := {
          allocations := fun identity => if identity == 0 then
            some ⟨.callerStack, ⟨{{CallerBytes}}, 1, []⟩, true, []⟩ else none
          cells := fun _ offset => ⟨BitVec.ofNat 8 (offset * {{ByteStep}} + {{ByteBias}}), true⟩
          views := [⟨0, 0, {{CallerBytes}}, true, true⟩]
          nextIdentity := 1 }

        """;

    // Claims every byte of the allocation and the returned stack after the extracted method runs.
    static string TransferOutcome(int fuel, string arguments, byte[] bytes, string stack) => $$"""
        (invoke Extracted.program {{fuel}} 0 [{{arguments}}] memory).map
          (fun (written, stack) => ((List.range {{CallerBytes}}).map
            (fun index => (written.cells 0 index).1.toNat), stack)) =
          .ok ([{{string.Join(", ", bytes)}}], {{stack}})
        """;

    static string LoopProof(byte[] expected)
    {
        var span = $".bufferSpan ⟨.address ⟨0, {LoopStart}⟩, {LoopWords}, {sizeof(uint)}, true⟩";
        var proof = new StringBuilder(TransferProofHeader(
            "The compiled loop complements each word of its span and preserves the surrounding bytes."));
        proof.AppendLine("/-- Vector iterations at element offsets zero and four, then one scalar step. -/");
        proof.AppendLine("theorem correctness :");
        proof.AppendLine("    " + TransferOutcome(LoopFuel, span, expected, "[]").Replace("\n", "\n    ") + " := by");
        proof.AppendLine("  cil_kernel_rfl");
        proof.AppendLine("#print axioms correctness");
        proof.AppendLine("end ExampleProof");
        return proof.ToString();
    }

    static string TransferProof(int width, int size, bool store, bool offset)
    {
        var proof = new StringBuilder(TransferProofHeader(
            "Compiled transfers agree with independent byte slices and preserve surrounding bytes."));
        var statements = new List<string>();
        foreach (var sample in TransferCases(size, offset))
        {
            var expected = TransferInput();
            var payload = TransferPayload(width);
            var arguments = new List<string>();
            if (store)
            {
                arguments.Add($".scalar (.v{width} {new BigInteger(payload, isUnsigned: true)})");
                payload.CopyTo(expected, sample.Destination);
            }
            arguments.Add($".reference (.address ⟨0, {sample.Reference}⟩)");
            if (offset)
            {
                arguments.Add($".scalar (.i64 {sample.Offset})");
            }
            var result = store ? "[]" :
                $"[.scalar (.v{width} {new BigInteger(expected.AsSpan(sample.Destination, width / 8), true)})]";
            statements.Add(TransferOutcome(TransferFuel, string.Join(", ", arguments), expected, result));
        }
        proof.AppendLine("/-- Unaligned references and native wrapping offsets match independent byte slices. -/");
        proof.AppendLine("theorem correctness :");
        proof.AppendLine(string.Join(" ∧\n",
            statements.Select(statement => "    " + statement.Replace("\n", "\n    "))));
        proof.AppendLine("    := by");
        proof.AppendLine("  repeat' constructor");
        proof.AppendLine("  all_goals with_unfolding_all rfl");
        proof.AppendLine("#print axioms correctness");
        proof.AppendLine("end ExampleProof");
        return proof.ToString();
    }
}
