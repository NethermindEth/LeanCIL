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

using System.Collections.Concurrent;
using System.Diagnostics;
using System.Diagnostics.Tracing;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics.X86;
using Mono.Cecil;
using Mono.Cecil.Cil;
using CompilerOptions = Mono.Cecil.MethodImplAttributes;

// .NET decides which handler takes an overflow, a zero divisor or a null access, and the model must return the same
// number or leave the method with the fault of the same instruction. Unoptimized and optimized code must agree.
const string ExampleName = "Examples.FaultHandlers";
const string InstructionSuffix = "Instructions";
// An aligned block or pointer access needs the alignment .NET gives a 64-bit word, which Tests.caller does not state.
const string AlignedCaller = """
    /-- `Tests.caller` with its word at 8-byte alignment. -/
    private def caller : CIL.Safety.Memory :=
      { Tests.caller with allocations := fun id =>
          if id = 0 then some ⟨.callerStack, ⟨8, 8, []⟩, true, [8]⟩ else none }
    """;
using var compiled = new CompiledMethods();
using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/FaultHandlers");
Directory.CreateDirectory(root);
var queue = new GeneratedQueue(verification, assembly);
using var metadata = ModuleDefinition.ReadModule(assembly);
var methods = metadata.GetType(ExampleName).Methods;
var instructionAssembly = WithInstructions();
var comparisons = 0;
var loaded = new Dictionary<string, Type>();
var rewrittenMethods = new HashSet<string>();
var word = Marshal.AllocHGlobal(sizeof(ulong));

(int, int)[] pairs = [(6, 2), (5, 0), (int.MinValue, -1), (int.MaxValue, 1), (0, 0)];
object[][] signedPairs = [.. pairs.Select(pair => new object[] { pair.Item1, pair.Item2 })];
foreach (var name in new[] { "Classify", "BaseClass", "Unrelated", "Cleaned" }) Compare(name, signedPairs);
Compare("Forwarded", [[7u, 4u], [7u, 0u]]);
Compare("Read", [[0UL, true], [0UL, false]]);
Compare("Magnitude", [[-7], [int.MinValue]]);
foreach (var name in new[] { "ReadField", "FieldAddress", "Clear", "ReadUnrelated" }) Compare(name, [[]]);
foreach (var name in new[] { "Write", "WriteField", "WriteFar" }) Compare(name, [[7UL]]);
foreach (var name in new[]
    { "ClassifyRemainder", "LibraryQuotient", "DiscardedQuotient", "FaultInCatch", "FaultInFinally" })
    Compare(name, signedPairs);
foreach (var name in new[] { "ReadFar", "DiscardedRead", "DiscardedAddress" }) Compare(name, [[]]);
Compare("ReadParameter", [[true], [false]]);
Compare("StoreThenRead", [[0UL]]);
Compare("FirstFault", [[5, 0, true], [5, 0, false], [6, 2, true], [6, 2, false]]);
Compare("CountedSteps", [[4, 2], [2, 4]]);
object[][] addresses = [[0UL, true], [0UL, false]];
object[][] blocks = [[0UL, true, 8u], [0UL, false, 8u], [0UL, false, 1u], [0UL, false, 0u]];
object[][] spans = [[0UL, true, 8], [0UL, true, 3], [0UL, false, 8], [0UL, false, 3]];
foreach (var name in new[] { "CopyFromNull", "CopyToNull", "FillNull", "CopyUnalignedBlock", "FillUnalignedBlock" })
    Compare(name, blocks);
foreach (var name in new[]
    { "ReadUnaligned", "WriteUnaligned", "LoadVector", "StoreVector", "StoreLowProduct", "WriteValue", "CompareNull" })
    Compare(name, addresses);
foreach (var name in new[] { "ReadPointer", "WritePointer" }) Compare(name, [[word], [(nint)0]]);
foreach (var name in new[] { "TryReadNumber", "TryReadValue", "TryWriteValue" }) Compare(name, spans);
Compare("StoreRemainder", [[0UL, true, 5], [0UL, false, 5], [0UL, true, 0], [0UL, false, 0]]);
foreach (var name in new[]
    { "LoadWideVector", "StoreVectorAtOffset", "NullableState", "NullableValue", "NullableDefault" })
    Compare(name, [[]]);
Compare("NullableFallback", [[7UL]]);
Compare("CopyUnrelated", [[0UL]]);
Compare("Clear", [[]], instructionAssembly);
foreach (var name in new[] { "CopyFromNull", "CopyToNull", "FillNull" }) Compare(name, blocks, instructionAssembly);
CheckKnownDepartures();
CheckCompilation();
queue.Flush();
Marshal.FreeHGlobal(word);
Console.WriteLine($"PASS fault handlers: {comparisons} runtime comparisons of catches, finally handlers and uncaught " +
    "faults, each in unoptimized and in optimized code");

void Compare(string name, object[][] inputs, string? rewritten = null)
{
    var image = rewritten ?? assembly;
    var suffix = rewritten is null ? "" : InstructionSuffix;
    if (rewritten is not null) rewrittenMethods.Add(name);
    var unoptimized = Compiled(image, "Unoptimized" + suffix, CompilerOptions.NoOptimization).GetMethod(name)!;
    var optimized = Compiled(image, "Optimized" + suffix, CompilerOptions.AggressiveOptimization).GetMethod(name)!;
    var claims = inputs.Select(input =>
    {
        // A method may write through an argument, so each call gets its own.
        var (slow, fast) = (Claim(name, unoptimized, [.. input]), Claim(name, optimized, [.. input]));
        return slow == fast ? slow : throw new InvalidOperationException(
            $"{name}({string.Join(", ", input)}): unoptimized code gave {slow} and optimized code {fast}");
    }).ToList();
    if (name == "Classify") claims.AddRange(FaultClasses());
    var output = Path.Combine(root, name + suffix);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "BoundaryProof.lean");
    File.WriteAllText(proof, $"""
        import Extracted
        import Tests.Support
        namespace ExampleProof
        {AlignedCaller}
        /-- Every outcome is the one .NET gave. -/
        theorem correctness :
          {string.Join(" \u2227\n  ", claims)} := by
          repeat' apply And.intro
          all_goals cil_kernel_rfl
        #print axioms correctness
        end ExampleProof

        """);
    comparisons += inputs.Length;
    var selector = methods.Single(candidate => candidate.Name == name).FullName;
    queue.Add(new(selector, proof, Path.Combine(output, "Verified"), Assembly: image),
        () => Console.WriteLine($"PASS {Path.GetFileName(output)}: {inputs.Length} runtime comparisons"));
}

string Claim(string name, MethodInfo method, object[] input)
{
    Marshal.WriteInt64(word, 0);
    var arguments = string.Join(", ", method.GetParameters().Zip(input, (parameter, value) =>
        parameter.ParameterType.IsByRef ? "Tests.reference" : Scalar(value)));
    string outcome;
    try
    {
        outcome = $".ok [{Scalar(method.Invoke(null, input)!)}]";
    }
    catch (TargetInvocationException error)
    {
        // The first instruction that can raise the fault did so: a checked sum precedes each division it guards.
        var body = methods.Single(candidate => candidate.Name == name).Body.Instructions;
        // The model states a width for a load and none for a block, whose first access is not one of the whole block.
        var copiesBlock = body.Any(instruction => instruction.Operand is MethodReference { Name: "CopyBlock" });
        var (fault, sites) = error.InnerException switch
        {
            OverflowException => (".arithmetic .overflow", new[] { Code.Add_Ovf, Code.Div }),
            DivideByZeroException => (".arithmetic .divideByZero", [Code.Div]),
            NullReferenceException when copiesBlock => (".memory .nullDereference .null 0", []),
            NullReferenceException => (".memory .nullDereference .null 8", [Code.Ldind_I8]),
            _ => throw new InvalidOperationException($"Unexpected exception from {name}", error)
        };
        var site = body.IndexOf(body.First(instruction => sites.Contains(instruction.OpCode.Code) ||
            sites.Length == 0 && instruction.Operand is MethodReference { Name: "CopyBlock" }));
        outcome = $".error \u27e80, {site}, {fault}\u27e9";
    }
    return $"(CIL.Safety.invoke Extracted.program 64 0 [{arguments}] caller).map Prod.snd = {outcome}";
}

static string Scalar(object value) => value switch
{
    bool flag => $".scalar (.i32 {(flag ? 1 : 0)})",
    int number => $".scalar (.i32 {(uint)number})",
    uint number => $".scalar (.i32 {number})",
    ulong number => $".scalar (.i64 {number})",
    nint address => address == 0 ? ".reference .null" : "Tests.reference",
    _ => throw new InvalidOperationException($"Unsupported value {value}")
};

// The model's base lists and object size must be those of the classes .NET runs.
static IEnumerable<string> FaultClasses()
{
    const BindingFlags Declared = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic |
        BindingFlags.DeclaredOnly;
    foreach (var (model, exception) in new[]
    {
        ("overflow", typeof(OverflowException)),
        ("divideByZero", typeof(DivideByZeroException)),
        ("nullReference", typeof(NullReferenceException))
    })
    {
        var lineage = new List<string>();
        var fields = 0;
        for (var type = exception; type != typeof(object); type = type.BaseType!)
        {
            lineage.Add($".object \"{type.Assembly.FullName}\" \"{type.FullName}\"");
            fields += type.GetFields(Declared).Length;
        }
        yield return $"CIL.Safety.FaultException.{model}.type.lineage = [{string.Join(", ", lineage)}]";
        yield return $"CIL.Safety.faultExceptionSize = {fields} * CIL.objectFieldSlot";
    }
}

// C# has no typed copy between two null references and no block instruction, so the clearing example becomes a typed
// copy and each call of an aligned block method becomes the instruction it stands for.
string WithInstructions()
{
    var folder = Path.Combine(root, InstructionSuffix);
    Directory.CreateDirectory(folder);
    var path = Path.Combine(folder, "Examples.dll");
    using var module = ModuleDefinition.ReadModule(assembly);
    var type = module.GetType(ExampleName);
    var body = type.Methods.Single(method => method.Name == "Clear").Body;
    var clear = body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Initobj);
    var nullReference = (MethodReference)clear.Previous.Operand;
    body.GetILProcessor().InsertBefore(clear, Instruction.Create(OpCodes.Call, nullReference));
    clear.OpCode = OpCodes.Cpobj;
    foreach (var instruction in type.Methods.SelectMany(method => method.Body.Instructions))
    {
        if (instruction.Operand is not MethodReference { DeclaringType.Name: "Unsafe" } called) continue;
        if (called.Name is not ("CopyBlock" or "InitBlock")) continue;
        instruction.OpCode = called.Name == "CopyBlock" ? OpCodes.Cpblk : OpCodes.Initblk;
        instruction.Operand = null;
    }
    module.Write(path);
    return path;
}

// The example class of an image under another name, with every method compiled at one optimization level.
Type Compiled(string image, string suffix, CompilerOptions level)
{
    if (loaded.TryGetValue(suffix, out var known)) return known;
    using var module = ModuleDefinition.ReadModule(image);
    var type = module.GetType(ExampleName);
    type.Name += suffix;
    AddKnownDepartures(type);
    // NoOptimization also stops inlining, so the private helpers keep the attributes they have.
    foreach (var method in type.Methods.Where(method => method.IsPublic)) method.ImplAttributes |= level;
    using var bytes = new MemoryStream();
    module.Write(bytes);
    var result = Assembly.Load(bytes.ToArray()).GetType(type.FullName)!;
    loaded.Add(suffix, result);
    return result;
}

// Four methods whose optimized code departs from CIL. Each takes a null reference and a zero, and returns 1 where it
// does not depart.
static void AddKnownDepartures(TypeDefinition type)
{
    var module = type.Module;
    var hardwareDivision = (MethodReference)module.GetType("Examples.TupleDivision").Methods
        .Single(method => method.Name == "Quotient").Body.Instructions
        .First(instruction => instruction.OpCode.Code == Code.Call).Operand;

    // result = 1; try { _ = -1 - address; result = 0; } catch (NullReferenceException) { } return result;
    Add("DroppedRead", 1, typeof(NullReferenceException), body =>
    {
        body.Emit(OpCodes.Ldc_I8, -1L);
        body.Emit(OpCodes.Ldarg_0);
        body.Emit(OpCodes.Ldind_I8);
        body.Emit(OpCodes.Sub);
        body.Emit(OpCodes.Pop);
        body.Emit(OpCodes.Ldc_I4_0);
        body.Emit(OpCodes.Stloc_0);
    });
    // result = 0; try { do { result++; _ = address; } while (++index < 10); } catch (NullReferenceException) { }
    // return result;
    Add("HoistedRead", 0, typeof(NullReferenceException), body =>
    {
        var top = Instruction.Create(OpCodes.Ldloc_0);
        body.Append(top);
        body.Emit(OpCodes.Ldc_I4_1);
        body.Emit(OpCodes.Add);
        body.Emit(OpCodes.Stloc_0);
        body.Emit(OpCodes.Ldarg_0);
        body.Emit(OpCodes.Ldind_I8);
        body.Emit(OpCodes.Pop);
        body.Emit(OpCodes.Ldloc_1);
        body.Emit(OpCodes.Ldc_I4_1);
        body.Emit(OpCodes.Add);
        body.Emit(OpCodes.Stloc_1);
        body.Emit(OpCodes.Ldloc_1);
        body.Emit(OpCodes.Ldc_I4, 10);
        body.Emit(OpCodes.Blt, top);
    });

    // result = 1; try { do { _ = address; _ = 1 / zero; counters += index; } while (++index < 10); }
    // catch (NullReferenceException) { } catch (DivideByZeroException) { result = 0; } return result;
    Add("ReorderedFaults", 1, typeof(NullReferenceException), body =>
    {
        // The JIT leaves a cheap read in a loop whose variables fill the registers, and still moves the division.
        var counters = Enumerable.Range(0, 40).Select(_ => new VariableDefinition(module.TypeSystem.Int32)).ToArray();
        foreach (var counter in counters) body.Body.Variables.Add(counter);
        var top = Instruction.Create(OpCodes.Ldarg_0);
        body.Append(top);
        body.Emit(OpCodes.Ldind_I8);
        body.Emit(OpCodes.Pop);
        body.Emit(OpCodes.Ldc_I4_1);
        body.Emit(OpCodes.Ldarg_1);
        body.Emit(OpCodes.Div);
        body.Emit(OpCodes.Pop);
        foreach (var counter in counters)
        {
            body.Emit(OpCodes.Ldloc, counter);
            body.Emit(OpCodes.Ldloc_1);
            body.Emit(OpCodes.Add);
            body.Emit(OpCodes.Stloc, counter);
        }
        body.Emit(OpCodes.Ldloc_1);
        body.Emit(OpCodes.Ldc_I4_1);
        body.Emit(OpCodes.Add);
        body.Emit(OpCodes.Stloc_1);
        body.Emit(OpCodes.Ldloc_1);
        body.Emit(OpCodes.Ldc_I4, 10);
        body.Emit(OpCodes.Blt, top);
    }, typeof(DivideByZeroException));

    // result = 1; try { DivRem(1, 0, 0); result = 0; } catch (DivideByZeroException) { } return result;
    Add("DroppedDivision", 1, typeof(DivideByZeroException), body =>
    {
        body.Emit(OpCodes.Ldc_I8, 1L);
        body.Emit(OpCodes.Ldc_I8, 0L);
        body.Emit(OpCodes.Ldc_I8, 0L);
        body.Emit(OpCodes.Call, hardwareDivision);
        body.Emit(OpCodes.Pop);
        body.Emit(OpCodes.Ldc_I4_0);
        body.Emit(OpCodes.Stloc_0);
    });

    // A catch of `caught` keeps the result and a catch of `misplaced` clears it.
    void Add(string name, int initial, Type caught, Action<ILProcessor> protectedRange, Type? misplaced = null)
    {
        var integer = module.TypeSystem.Int32;
        var method = new MethodDefinition(name,
            Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, integer);
        method.Parameters.Add(new ParameterDefinition(new ByReferenceType(module.TypeSystem.UInt64)));
        method.Parameters.Add(new ParameterDefinition(integer));
        method.Body.InitLocals = true;
        method.Body.Variables.Add(new VariableDefinition(integer));
        method.Body.Variables.Add(new VariableDefinition(integer));
        var body = method.Body.GetILProcessor();
        var (start, handler, end) = (Instruction.Create(OpCodes.Nop), Instruction.Create(OpCodes.Pop),
            Instruction.Create(OpCodes.Ldloc_0));
        body.Emit(OpCodes.Ldc_I4, initial);
        body.Emit(OpCodes.Stloc_0);
        body.Append(start);
        protectedRange(body);
        body.Emit(OpCodes.Leave, end);
        body.Append(handler);
        body.Emit(OpCodes.Leave, end);
        var clearing = end;
        if (misplaced is not null)
        {
            clearing = Instruction.Create(OpCodes.Pop);
            body.Append(clearing);
            body.Emit(OpCodes.Ldc_I4_0);
            body.Emit(OpCodes.Stloc_0);
            body.Emit(OpCodes.Leave, end);
        }
        body.Append(end);
        body.Emit(OpCodes.Ret);
        Catch(caught, handler, clearing);
        if (misplaced is not null) Catch(misplaced, clearing, end);
        type.Methods.Add(method);

        void Catch(Type exception, Instruction first, Instruction next) =>
            method.Body.ExceptionHandlers.Add(new ExceptionHandler(ExceptionHandlerType.Catch)
            {
                TryStart = start, TryEnd = handler, HandlerStart = first, HandlerEnd = next,
                CatchType = module.ImportReference(exception)
            });
    }
}

// docs/SOUNDNESS-RUNTIME.md names each case here, so a runtime that no longer departs fails until the text changes.
void CheckKnownDepartures()
{
    foreach (var name in new[] { "DroppedRead", "HoistedRead", "ReorderedFaults", "DroppedDivision" })
    {
        if (name == "DroppedDivision" && !X86Base.X64.IsSupported)
        {
            Console.WriteLine($"SKIP {name}: X86Base.X64 is unsupported on this machine");
            continue;
        }
        var (slow, fast) = (Result("Unoptimized", name), Result("Optimized", name));
        if ((slow, fast) != (1, 0)) throw new InvalidOperationException(
            $"{name}: unoptimized code gave {slow} and optimized code {fast}, where 1 and 0 are documented");
        Console.WriteLine($"PASS {name}: optimized code departs as documented");
    }
    int Result(string level, string name) =>
        loaded[level].GetMethod(name)!.CreateDelegate<Departure>()(ref Unsafe.NullRef<ulong>(), 0);
}

// The comparison says nothing about optimized code unless the runtime reports that optimized code ran.
void CheckCompilation()
{
    var called = loaded.SelectMany(pair =>
    {
        var level = pair.Key.StartsWith("Optimized", StringComparison.Ordinal) ? "Optimized" : "MinOptJitted";
        return pair.Value.GetMethods(BindingFlags.Static | BindingFlags.Public)
            .Where(method => pair.Key is "Unoptimized" or "Optimized" || rewrittenMethods.Contains(method.Name))
            .Where(method => method.Name != "DroppedDivision" || X86Base.X64.IsSupported)
            .Select(method => (Method: pair.Value.FullName + "." + method.Name, Level: level));
    }).ToArray();
    var inlined = loaded["Optimized"].FullName + ".LoadInlined";
    // The runtime delivers its events on another thread.
    var waited = Stopwatch.StartNew();
    while (waited.Elapsed < TimeSpan.FromSeconds(30) &&
        !(called.All(entry => compiled.Levels.ContainsKey(entry.Method)) && compiled.Inlined.ContainsKey(inlined)))
        Thread.Sleep(50);
    var wrong = called.Select(entry =>
            (entry.Method, entry.Level, Reported: compiled.Levels.GetValueOrDefault(entry.Method, "unreported")))
        .Where(entry => entry.Reported != entry.Level)
        .Select(entry => $"{entry.Method} ran as {entry.Reported} code, expected {entry.Level}").ToArray();
    if (wrong.Length != 0) throw new InvalidOperationException(string.Join('\n', wrong));
    if (!compiled.Inlined.ContainsKey(inlined)) throw new InvalidOperationException($"{inlined} was not inlined");
    Console.WriteLine($"PASS compilation: {called.Length} methods ran at the optimization level they were given");
}

delegate int Departure(ref ulong address, int zero);

// How the runtime reports that it compiled each example method, and which of their callees it inlined.
sealed class CompiledMethods : EventListener
{
    const EventKeywords JitKeyword = (EventKeywords)0x10, InliningKeyword = (EventKeywords)0x1000;
    // MethodFlags holds the level from bit 7, in the order of CoreCLR's PrepareCodeConfig::JitOptimizationTier.
    const int LevelShift = 7, LevelMask = 7;
    static readonly string[] LevelNames = ["Unknown", "MinOptJitted", "Optimized", "QuickJitted", "OptimizedTier1",
        "OptimizedTier1OSR", "InstrumentedTier", "InstrumentedTierOptimized"];
    public ConcurrentDictionary<string, string> Levels { get; } = new();
    public ConcurrentDictionary<string, bool> Inlined { get; } = new();

    protected override void OnEventSourceCreated(EventSource source)
    {
        if (source.Name == "Microsoft-Windows-DotNETRuntime")
            EnableEvents(source, EventLevel.Verbose, JitKeyword | InliningKeyword);
    }

    protected override void OnEventWritten(EventWrittenEventArgs written)
    {
        string Text(string field) => (string)written.Payload![written.PayloadNames!.IndexOf(field)]!;
        if (written.EventName is not { } name) return;
        if (name.StartsWith("MethodLoadVerbose", StringComparison.Ordinal))
        {
            var flags = Convert.ToUInt32(written.Payload![written.PayloadNames!.IndexOf("MethodFlags")]);
            Levels[Text("MethodNamespace") + "." + Text("MethodName")] = LevelNames[(flags >> LevelShift) & LevelMask];
        }
        else if (name.StartsWith("MethodJitInliningSucceeded", StringComparison.Ordinal))
            Inlined[Text("InlineeNamespace") + "." + Text("InlineeName")] = true;
    }
}
