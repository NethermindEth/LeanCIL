#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ../scripts/Checking/BatchVerification.cs
#:include GeneratedEvidence.cs
#:include RejectedEvidence.cs
#:include PinnedMetadata.cs

using System.Buffers;
using System.Reflection;
using System.Reflection.Emit;
using Mono.Cecil;
using Mono.Cecil.Cil;
using EmitOpCodes = System.Reflection.Emit.OpCodes;

using Program verification = new();
verification.EnsureExtractorBuilt();
var assembly = At("Examples/Assembly/bin/Examples.dll");
using var metadata = ModuleDefinition.ReadModule(assembly);
var methods = metadata.GetType("Examples.ArrayPooling").Methods.ToDictionary(method => method.Name);
CheckPoolSignatures(assembly, methods);
CheckPoolHost(assembly);
CheckBooleanCallBoundary();
Run(["lake", "build", "Tests.ArrayPools", "Tests.ArrayPoolCalls"], verification.CheckoutPackage());
var root = At("artifacts/ArrayPooling");
var cases = new[]
{
    new PoolCase("FinallyReturns", "[.scalar (.i32 3), .scalar (.i32 1)]",
        ".ok [.scalar (.i32 37)]", 0, "[List.replicate 16 0]", AnyPrior: true),
    new PoolCase("FinallyReturns", "[.scalar (.i32 3), .scalar (.i32 0)]",
        ".error (.arithmetic .divideByZero)", 0, "[List.replicate 16 0]", AnyPrior: true),
    new PoolCase("EarlyReturn", "[.scalar (.i32 3), .scalar (.i32 1)]",
        ".ok [.scalar (.i32 3)]", 0, "[List.replicate 16 93]"),
    new PoolCase("EarlyReturn", "[.scalar (.i32 3), .scalar (.i32 0)]",
        ".ok [.scalar (.i32 23)]", 0, "[23 :: List.replicate 15 93]"),
    new PoolCase("ForgotToReturn", "[.scalar (.i32 3)]", ".ok [.scalar (.i32 41)]", 1, "[41 :: List.replicate 15 93]"),
    new PoolCase("RentFromField", "[.scalar (.i32 3)]", ".ok [.scalar (.i32 16)]", 0, "[List.replicate 16 93]"),
    new PoolCase("NestedFinally", "[.scalar (.i32 3), .scalar (.i32 3)]",
        ".ok []", 0, "[List.replicate 16 0, List.replicate 16 0]"),
    new PoolCase("NestedFinally", "[.scalar (.i32 3), .scalar (.i32 (-1))]",
        ".error (.thrown .argumentOutOfRange)", 0, "[List.replicate 16 0]"),
    new PoolCase("ReturnTwice", "[.scalar (.i32 3)]",
        ".error (poolViolation \"rental has already been returned\")", 0, "[List.replicate 16 93]"),
    new PoolCase("ReadReturnedSpan", "[.scalar (.i32 3)]",
        ".error (.memory .unreadable (.address ⟨1, 0⟩) 1)", 0, "[19 :: List.replicate 15 93]"),
    new PoolCase("WriteReturnedSpan", "[.scalar (.i32 3)]",
        ".error (.memory .unwritable (.address ⟨1, 0⟩) 1)", 0, "[List.replicate 16 93]"),
    new PoolCase("ReturnNewArray", "[.scalar (.i32 3)]",
        ".error (poolViolation \"array has no rental obligation\")", 0, "[]"),
    new PoolCase("ReturnUnrented", "[.array ⟨.null, 0, .unsigned8⟩]",
        ".error (.thrown .argumentNull)", 0, "[]"),
    new PoolCase("ReturnToPool", "[.object .null, .array ⟨.null, 0, .unsigned8⟩]",
        ".error (.thrown .nullReference)", 0, "[]"),
    new PoolCase("ReturnNull", "[.object (.address ⟨0, 0⟩)]", ".error (.thrown .argumentNull)", 0, "[]"),
    new PoolCase("ReturnNull", "[.object .null]", ".error (.thrown .nullReference)", 0, "[]"),
    new PoolCase("RentBytes", "[.scalar (.i32 0x7fffffff)]", ".error (.thrown .outOfMemory)", 0, "[]"),
    new PoolCase("RentCharacters", "[.scalar (.i32 3)]",
        ".ok [.array ⟨.address ⟨1, 0⟩, 16, .character⟩]", 1, "[List.replicate 32 93]", ".character"),
    new PoolCase("RentIntegers", "[.scalar (.i32 3)]",
        ".ok [.array ⟨.address ⟨1, 0⟩, 16, .signed32⟩]", 1, "[List.replicate 64 93]", ".signed32")
};
var pending = new GeneratedQueue(verification, assembly);
foreach (var group in cases.GroupBy(sample => sample.Method))
{
    var method = methods[group.Key];
    var output = Path.Combine(root, group.Key);
    Run(Extract("extract", assembly, "Examples", method.FullName, output, "scalar"));
    var proof = Path.Combine(output, "Proof.lean");
    File.WriteAllText(proof, PoolProof(group));
    pending.Add(new(method.FullName, proof, output, Profile: "scalar"),
        () => Console.WriteLine($"PASS compiled pool cleanup: {group.Key}"));
}
pending.Flush();
// The outline walk takes a pool call's model before it would resolve the call as a virtual target.
var outlined = Path.Combine(root, "Outline", "ForgotToReturn");
Run(Extract("extract", assembly, "Examples", methods["ForgotToReturn"].FullName, outlined, "scalar"));
var outline = Path.Combine(root, "Outline", "ForgotToReturnProof.lean");
File.Delete(outline);
var started = Execute(["dotnet", ExtractorPath, "new-proof", outlined, outline]);
if (started.Code != 0 || !File.Exists(outline))
{
    throw new InvalidOperationException("new-proof did not outline ForgotToReturn: " + started.Output);
}
Console.WriteLine("PASS new-proof outlines a pooled method");
foreach (var (name, member) in new[]
    { ("ReferenceElements", "get_Shared"), ("FloatingElements", "get_Shared"), ("CustomPool", "Create") })
{
    var method = methods[name];
    var call = method.Body.Instructions.Select(instruction => instruction.Operand)
        .OfType<MethodReference>().Single(reference => reference.Name == member);
    var output = Path.Combine(root, "Rejected", method.Name);
    Directory.CreateDirectory(output);
    var extracted = Path.Combine(output, "Extracted.lean");
    File.Delete(extracted);
    var rejected = Execute(Extract("extract", assembly, "Examples", method.FullName, output, "scalar"));
    if (rejected.Code == 0 || File.Exists(extracted) ||
        !rejected.Stderr.Contains($"Rejected external call: {call.FullName}", StringComparison.Ordinal))
    {
        throw new InvalidOperationException($"Expected rejection at {call.FullName} in {name}. {rejected.Output}");
    }
}
Console.WriteLine("PASS unsupported pool element types and custom pools rejected");

partial class Program
{
    /// <summary>
    /// A compiled run from two rentals whose prior bytes are all 93, or arbitrary when <c>AnyPrior</c> is set.
    /// </summary>
    private sealed record PoolCase(string Method, string Arguments, string Result, int Outstanding, string Bytes,
        string Element = ".unsigned8", bool AnyPrior = false);

    private static string PoolProof(IEnumerable<PoolCase> cases)
    {
        // Lean skips its whnf cache for terms with a free variable, so arbitrary prior bytes cost about 40 times more.
        var anyPrior = cases.Any(sample => sample.AnyPrior);
        var statements = cases.Select(sample => $"observe {(sample.AnyPrior ? "prior" : "(fun _ => 93)")} " +
            $"{sample.Arguments} = ({sample.Result}, {sample.Outstanding}, {sample.Bytes})");
        return """
            import Extracted
            import CIL.Safety.Execution

            /-! Compiled pool calls preserve contents and expose their cleanup obligations. -/

            namespace ExampleProof
            open CIL CIL.Safety

            /-- Two available rentals with excess capacity and the given prior contents. -/
            private def initial (prior : Nat → BitVec 8) : Safety.Memory :=
              { Memory.empty with
                allocations := fun identity => if identity == 0 then
                  some ⟨.object ⟨.objectConstructor "Fixture" "Pool", []⟩, ⟨0, 8, []⟩, true, [0]⟩
                  else none
                nextIdentity := 1
                pools := {
                  shared := [(ELEMENT, 0)]
                  choices := List.replicate 2 ⟨0, 16, .supplied prior, true⟩ } }

            /-- Observe returned values or the exact fault, outstanding rentals and all rental bytes. -/
            private def observe (prior : Nat → BitVec 8) (arguments : List Safety.Value) :
                ExecutionResult (List Safety.Value) × Nat × List (List Nat) :=
              let result := invokeWithFaultState Extracted.program 1000 0 arguments (initial prior)
              let (outcome, memory) : ExecutionResult (List Safety.Value) × Safety.Memory :=
                match result with
                | .ok (memory, values) => (.ok values, memory)
                | .error fault => (.error fault.location.fault, fault.unwoundMemory)
              (outcome, memory.pools.obligations.length, memory.pools.leases.map fun lease =>
                (List.range (lease.length * lease.element.width)).map fun offset =>
                  (memory.cells lease.identity offset).bits.toNat)

            set_option maxRecDepth 32768 in
            BUDGET/-- Each exit has the expected result, cleanup obligation count and complete buffer contents. -/
            theorem correctnessPRIOR :
            """.Replace("ELEMENT", cases.First().Element, StringComparison.Ordinal)
                .Replace("BUDGET", anyPrior ? "set_option maxHeartbeats 2000000 in\n" : "", StringComparison.Ordinal)
                .Replace("PRIOR", anyPrior ? " (prior : Nat → BitVec 8)" : "", StringComparison.Ordinal) +
            "\n    " + string.Join(" ∧\n    ", statements) + " := by\n" +
            "  repeat' constructor\n  all_goals with_unfolding_all rfl\n" +
            "#print axioms correctness\nend ExampleProof\n";
    }

    private static void CheckPoolHost(string assembly)
    {
        var fixture = Assembly.LoadFile(assembly).GetType("Examples.ArrayPooling")!;
        var normal = fixture.GetMethod("FinallyReturns")!;
        if ((int)normal.Invoke(null, [3, 1])! != 37 ||
            (int)fixture.GetMethod("EarlyReturn")!.Invoke(null, [3, true])! != 3 ||
            (int)fixture.GetMethod("EarlyReturn")!.Invoke(null, [3, false])! != 23 ||
            (int)fixture.GetMethod("RentFromField")!.Invoke(null, [3])! != 16)
        {
            throw new InvalidOperationException("Host pool results differ from the compiled proof cases");
        }
        ExpectHostException<DivideByZeroException>(normal, [3, 0]);
        var returnNull = fixture.GetMethod("ReturnNull")!;
        ExpectHostException<ArgumentNullException>(returnNull, [ArrayPool<byte>.Shared]);
        ExpectHostException<NullReferenceException>(returnNull, [null]);
        ExpectHostException<OutOfMemoryException>(fixture.GetMethod("RentBytes")!, [int.MaxValue]);
        Console.WriteLine("PASS independent host return values and exceptions");
    }

    private static void ExpectHostException<TException>(MethodInfo method, object?[] arguments)
        where TException : Exception
    {
        try
        {
            method.Invoke(null, arguments);
        }
        catch (TargetInvocationException exception) when (exception.InnerException?.GetType() == typeof(TException))
        {
            return;
        }
        throw new InvalidOperationException($"{method.Name} returned instead of throwing {typeof(TException).Name}");
    }

    private static void CheckBooleanCallBoundary()
    {
        var callee = new DynamicMethod("BooleanValue", typeof(int), [typeof(bool)]);
        var body = callee.GetILGenerator();
        body.Emit(EmitOpCodes.Ldarg_0);
        body.Emit(EmitOpCodes.Ret);
        foreach (var (argument, expected) in new[] { (256, 0), (257, 1), (258, 2), (-256, 0), (-1, 255) })
        {
            var caller = new DynamicMethod("CallBoolean", typeof(int), Type.EmptyTypes);
            var instructions = caller.GetILGenerator();
            instructions.Emit(EmitOpCodes.Ldc_I4, argument);
            instructions.Emit(EmitOpCodes.Call, callee);
            instructions.Emit(EmitOpCodes.Ret);
            var actual = caller.CreateDelegate<Func<int>>()();
            if (actual != expected)
            {
                throw new InvalidOperationException(
                    $"Boolean call argument {argument}: expected {expected}, got {actual}");
            }
        }
        Console.WriteLine("PASS independent host Boolean call argument narrowing");
    }

    private static void CheckPoolSignatures(string assembly, Dictionary<string, MethodDefinition> methods)
    {
        var extractor = Assembly.Load(File.ReadAllBytes(ExtractorPath));
        var admits = extractor.GetType("Nethermind.LeanCIL.ArrayPools", true)!
            .GetMethod("CallModel", BindingFlags.Static | BindingFlags.NonPublic)!;
        var mutations = new (string Name, Action<MethodReference, ModuleDefinition> Change)[]
        {
            ("instance flag", (call, _) => call.HasThis = !call.HasThis),
            ("explicit this", (call, _) => call.ExplicitThis = true),
            ("vararg", (call, _) => call.CallingConvention = MethodCallingConvention.VarArg),
            ("method generic", (call, _) => call.GenericParameters.Add(new GenericParameter(call))),
            ("extra parameter", (call, module) =>
                call.Parameters.Add(new ParameterDefinition(module.TypeSystem.Int32))),
            ("wrong result", (call, module) => call.ReturnType = module.TypeSystem.Int32),
            ("floating element", (call, module) =>
                ((GenericInstanceType)call.DeclaringType).GenericArguments[0] = module.TypeSystem.Double),
            ("reference element", (call, module) =>
                ((GenericInstanceType)call.DeclaringType).GenericArguments[0] = module.TypeSystem.String)
        };
        foreach (var name in new[] { "get_Shared", "Rent", "Return" })
        {
            foreach (var (mutation, change) in mutations)
            {
                using var metadata = new PinnedMetadata(extractor, assembly);
                var fixture = metadata.Module.GetType(methods["FinallyReturns"].DeclaringType.FullName).Methods
                    .Single(method => method.Name == "FinallyReturns");
                var instruction = fixture.Body.Instructions.First(instruction =>
                    instruction.Operand is MethodReference call && call.Name == name);
                var call = (MethodReference)instruction.Operand;
                if (!(bool)admits.Invoke(null, [call, instruction.OpCode.Code])!)
                {
                    throw new InvalidOperationException($"Original pool signature rejected: {name}");
                }
                var wrongOpcode = instruction.OpCode.Code == Code.Call ? Code.Callvirt : Code.Call;
                if ((bool)admits.Invoke(null, [call, wrongOpcode])!)
                {
                    throw new InvalidOperationException($"Wrong pool opcode admitted: {name}");
                }
                change(call, metadata.Module);
                if ((bool)admits.Invoke(null, [call, instruction.OpCode.Code])!)
                {
                    throw new InvalidOperationException($"Malformed pool signature admitted: {name}, {mutation}");
                }
            }
        }
        Console.WriteLine("PASS exact pool signatures and opcodes");
    }
}
