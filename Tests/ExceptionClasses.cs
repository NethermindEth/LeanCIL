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

using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;

// A pinned class over System.Exception: its constructor's base call runs the bound CoreLib Exception(string) rows,
// and the caller throws the allocated object as its own class. CheckedFormatted builds the message with a compiled
// interpolated string, which folds into a fresh string whose characters are not modelled.
using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/ExceptionClasses");
Directory.CreateDirectory(root);
const string Selector = "ExceptionClasses::Checked(uint)";
var queue = new GeneratedQueue(verification, assembly);
var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.ExceptionClasses")!;
using var metadata = ModuleDefinition.ReadModule(assembly);
string Run(uint value, string memory = "CIL.Safety.Memory.empty") =>
    $"CIL.Safety.invoke Extracted.program 256 0 [.scalar (.i32 {value})] {memory}";
// A literal message needs the loader's literal bindings, so the throwing path enters with them.
const string Loaded = "CIL.Safety.LiteralImage.initialMemory (Extracted.methodEvidence.map (·.original))";
var readerClass = "(.object " + System.Text.Json.JsonSerializer.Serialize(metadata.Assembly.Name.FullName) +
    " \"Examples.ReaderException\" : CIL.Extraction.TypeExpr)";
foreach (var name in new[] { "Checked", "CheckedFormatted" })
{
    var body = metadata.GetType("Examples.ExceptionClasses").Methods.Single(method => method.Name == name)
        .Body.Instructions;
    var throwPc = body.IndexOf(body.Single(instruction => instruction.OpCode.Code == Code.Throw));
    var claims = new List<string>();
    foreach (var value in new uint[] { 0, 7, 255, 256, uint.MaxValue })
    {
        try
        {
            var returned = (uint)runtime.GetMethod(name)!.Invoke(null, [value])!;
            claims.Add($"({Run(value)}).map Prod.snd = .ok [.scalar (.i32 {returned})]");
        }
        catch (TargetInvocationException error) when (error.InnerException?.GetType().Name == "ReaderException")
        {
            claims.Add($"(match {Loaded} with | .ok memory => (match {Run(value, "memory")} with " +
                $"| .error ⟨0, {throwPc}, .thrownClass identity⟩ => decide (identity = {readerClass}) " +
                "| _ => false) | .error _ => false) = true");
        }
    }
    foreach (var profile in new[] { "scalar", "x64-v3" })
    {
        var output = Path.Combine(root, name, profile);
        Directory.CreateDirectory(output);
        var proof = Path.Combine(output, "Proof.lean");
        File.WriteAllText(proof, "import Extracted\nimport CIL.Safety.Execution\nimport CIL.Safety.LiteralImage\n" +
            "namespace ExampleProof\n" +
            "/-- The checked value returns, and a value past a byte raises the declared class at its throw. -/\n" +
            "theorem correctness :\n  " + string.Join(" ∧\n  ", claims) +
            " := by\n  repeat' apply And.intro\n  all_goals cil_kernel_rfl\n" +
            "#print axioms correctness\nend ExampleProof\n");
        queue.Add(new($"ExceptionClasses::{name}(uint)", proof, Path.Combine(output, "Verified"), Profile: profile),
            () => Console.WriteLine(
                $"PASS declared exception class {name} ({profile}): {claims.Count} runtime comparisons"));
    }
}

// The carried CoreLib rows are the Windows x64 image, so an arm64 extraction leaves the base call unbound.
var arm = Path.Combine(root, "arm64");
Directory.CreateDirectory(arm);
var refused = Execute(Extract("extract", assembly, "Examples", Selector, arm, "arm64-advsimd"));
if (refused.Code == 0 || File.Exists(Path.Combine(arm, "Extracted.lean")) ||
    !refused.Output.Contains("Rejected external call: System.Void System.Exception::.ctor(System.String)",
        StringComparison.Ordinal))
    throw new InvalidOperationException("arm64 bound a System.Exception base call:\n" + refused.Output);
Console.WriteLine("PASS arm64 refuses the unbound System.Exception base call");

static bool Interpolated(MethodReference method) =>
    method.DeclaringType.FullName == "System.Runtime.CompilerServices.DefaultInterpolatedStringHandler";

// A base call to another System.Exception constructor stays unbound, and a field of the class read outside its
// bound constructor needs CoreLib rows only that constructor carries.
foreach (var (mutation, marker) in new[]
{
    ("parameterless-base", "Rejected external call: System.Void System.Exception::.ctor()"),
    ("field-read", "Unsupported member of a System.Exception class: Examples.ReaderException"),
    ("handler-load", "Unsupported use of an interpolated string handler"),
    ("literal-length", "Unsupported use of an interpolated string handler")
})
{
    var output = Path.Combine(root, "Reject-" + mutation);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var reader = module.GetType("Examples.ReaderException");
        if (mutation == "parameterless-base")
        {
            var constructor = reader.Methods.Single(method => method.IsConstructor).Body;
            var call = constructor.Instructions.Single(instruction => instruction.OpCode.Code == Code.Call);
            var baseType = ((MethodReference)call.Operand).DeclaringType;
            call.Operand = new MethodReference(".ctor", module.TypeSystem.Void, baseType) { HasThis = true };
            constructor.GetILProcessor().Remove(call.Previous);
        }
        else if (mutation == "literal-length")
        {
            // The handler's constructor rents from its stated lengths, so a length the compiler would not emit could
            // request more than an array holds; without its fold the handler local is refused.
            var formatted = module.GetType("Examples.ExceptionClasses").Methods
                .Single(method => method.Name == "CheckedFormatted").Body;
            var constructor = formatted.Instructions.Single(instruction =>
                instruction.Operand is MethodReference { Name: ".ctor" } method && Interpolated(method));
            formatted.GetILProcessor().Replace(constructor.Previous.Previous,
                Instruction.Create(OpCodes.Ldc_I4, 0x7FFFFFF0));
        }
        else if (mutation == "handler-load")
        {
            // Copying the handler outside its fold would read state the fold does not model.
            var formatted = module.GetType("Examples.ExceptionClasses").Methods
                .Single(method => method.Name == "CheckedFormatted").Body;
            var il = formatted.GetILProcessor();
            var raise = formatted.Instructions.Single(instruction => instruction.OpCode.Code == Code.Throw);
            il.InsertBefore(raise, il.Create(OpCodes.Ldloc, formatted.Variables[0]));
            il.InsertBefore(raise, il.Create(OpCodes.Pop));
        }
        else
        {
            var code = new FieldDefinition("Code", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Int32);
            reader.Fields.Add(code);
            var checkedBody = module.GetType("Examples.ExceptionClasses").Methods
                .Single(method => method.Name == "Checked").Body;
            var il = checkedBody.GetILProcessor();
            var raise = checkedBody.Instructions.Single(instruction => instruction.OpCode.Code == Code.Throw);
            il.InsertBefore(raise, il.Create(OpCodes.Dup));
            il.InsertBefore(raise, il.Create(OpCodes.Ldfld, code));
            il.InsertBefore(raise, il.Create(OpCodes.Pop));
        }
        module.Write(dll);
    }
    var selector = mutation is "handler-load" or "literal-length"
        ? "ExceptionClasses::CheckedFormatted(uint)" : Selector;
    var result = Execute(Extract("extract", dll, "Examples", selector, output, "x64-v3"));
    if (result.Code == 0 || File.Exists(Path.Combine(output, "Extracted.lean")) ||
        !result.Output.Contains(marker, StringComparison.Ordinal))
        throw new InvalidOperationException($"Accepted {mutation}:\n{result.Output}");
    Console.WriteLine("PASS rejection: " + mutation);
}
// Only the slices of a bound base call define System.Exception for the reader's class, so a literal-message
// construction of another overload in a method that allocates that class keeps its fold, and the base call still binds.
var ordered = Path.Combine(root, "Accept-other-overload-first");
Directory.CreateDirectory(ordered);
var orderedDll = Path.Combine(ordered, "Examples.dll");
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var runtimeScope = module.AssemblyReferences.Single(name => name.Name == "System.Runtime");
    var argument = new TypeReference("System", "ArgumentException", module, runtimeScope);
    var constructor = new MethodReference(".ctor", module.TypeSystem.Void, argument) { HasThis = true };
    constructor.Parameters.Add(new ParameterDefinition(module.TypeSystem.String));
    constructor.Parameters.Add(new ParameterDefinition(module.TypeSystem.String));
    var checkedBody = module.GetType("Examples.ExceptionClasses").Methods
        .Single(method => method.Name == "Checked").Body;
    var il = checkedBody.GetILProcessor();
    var start = checkedBody.Instructions[0];
    il.InsertBefore(start, il.Create(OpCodes.Ldarg_0));
    il.InsertBefore(start, il.Create(OpCodes.Ldc_I4, 1000));
    il.InsertBefore(start, il.Create(OpCodes.Bne_Un, start));
    il.InsertBefore(start, il.Create(OpCodes.Ldstr, "parameter"));
    il.InsertBefore(start, il.Create(OpCodes.Ldstr, "message"));
    il.InsertBefore(start, il.Create(OpCodes.Newobj, constructor));
    il.InsertBefore(start, il.Create(OpCodes.Throw));
    module.Write(orderedDll);
}
var accepted = Execute(Extract("extract", orderedDll, "Examples", Selector, ordered, "x64-v3"));
if (accepted.Code != 0 || !File.Exists(Path.Combine(ordered, "Extracted.lean")))
    throw new InvalidOperationException("Another overload earlier in the extraction unbound the base call:\n" +
        accepted.Output);
var orderedProof = Path.Combine(ordered, "Proof.lean");
File.WriteAllText(orderedProof, $$"""
    import Extracted
    import CIL.Safety.Execution
    import CIL.Safety.LiteralImage
    namespace ExampleProof
    /-- Each input past a byte raises the exception its path constructs. The program holds the CoreLib
        constructor of the reader's base call and none for the folded construction. -/
    theorem correctness :
        (match {{Loaded}} with
          | .ok memory =>
            (match {{Run(1000, "memory")}}, {{Run(256, "memory")}} with
              | .error ⟨0, 6, .thrown .argument⟩, .error ⟨0, 12, .thrownClass identity⟩ =>
                decide (identity = {{readerClass}})
              | _, _ => false)
          | .error _ => false) = true ∧
        [CIL.Runtime.Net11WinX64.Core.ExceptionMessageCtor.definition.token,
          CIL.Runtime.Net11WinX64.Core.ArgumentCtor.definition.token].map
            (Extracted.specializedMethods.map (·.closed.token)).contains = [true, false] := by
      exact ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩
    #print axioms correctness
    end ExampleProof
    """);
queue.Add(new(Selector, orderedProof, Path.Combine(ordered, "Verified"), Assembly: orderedDll, Profile: "x64-v3"),
    () => Console.WriteLine("PASS the base call binds after another overload's construction, which keeps its fold"));
queue.Flush();
