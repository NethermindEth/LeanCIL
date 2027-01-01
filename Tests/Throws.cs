#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include PreparedLeanFixtures.cs
#:include RejectedEvidence.cs
#:include GeneratedEvidence.cs
#:include ../scripts/Checking/BatchVerification.cs
#:include ExceptionMembers.cs
#:include ContractVariants.cs
#:include ../Extractor/InterpolationSize.cs

using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;

using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/Throws");
Directory.CreateDirectory(root);
var rejected = new RejectedEvidence(root);
var queue = new GeneratedQueue(verification, assembly);
var controls = new GeneratedEvidence(Path.Combine(root, "EvidenceControls"));
var constructorProof = File.ReadAllText(At("Tests/ExceptionConstructor/Proof.lean"));
var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.Throws")!;
using var exampleModule = ModuleDefinition.ReadModule(assembly);
var throwMethods = exampleModule.GetType("Examples.Throws").Methods;
RequireLeanFixtures("CIL.Extraction.Translation", "CIL.Safety.Execution");

CheckInterpolation();
CheckArgumentMessages();
CheckTwoOverloads();
CheckNamedTypes();
CheckNamedThrows();
CheckPointerSignatures();

void CheckPointerSignatures()
{
    // A tuple in either position names a System.Runtime type outside the constructor's slice.
    foreach (var (name, tupleResult, tupleArgument) in new[]
    {
        ("PrimitivePointer", false, false), ("TupleResult", true, false), ("TupleArgument", false, true)
    })
    {
        var dll = Path.Combine(root, name + ".dll");
        using var module = ModuleDefinition.ReadModule(assembly);
        var method = module.GetType("Examples.Throws").Methods.Single(candidate => candidate.Name == "Message");
        var tuple = module.GetType("Examples.ValueTuples").Methods.Single(candidate => candidate.Name == "Pair")
            .ReturnType;
        var pointer = new FunctionPointerType { ReturnType = tupleResult ? tuple : module.TypeSystem.Int32 };
        pointer.Parameters.Add(new ParameterDefinition(tupleArgument ? tuple : module.TypeSystem.Int32));
        method.Parameters.Add(new ParameterDefinition(pointer));
        module.Write(dll);

        var folder = Path.Combine(root, name);
        Run(Extract("extract", dll, "Examples", method.FullName, folder));
        var extracted = Path.Combine(folder, "Extracted.lean");
        var bound = File.ReadAllText(extracted).Contains("def program : Program := boundPackage.methods",
            StringComparison.Ordinal);
        if (bound != (!tupleResult && !tupleArgument))
            throw new InvalidOperationException("Unexpected constructor binding for " + method.FullName);
        controls.Add(extracted, "PASS constructor selection and pointer layout: " + name);
    }
}

void CheckNamedThrows()
{
    foreach (var (method, fault, exception) in new[]
    {
        ("ThrowDestination", "argument", typeof(ArgumentException)),
        ("ThrowLength", "argumentOutOfRange", typeof(ArgumentOutOfRangeException))
    })
    {
        var entry = runtime.GetMethod(method)!;
        foreach (var name in new string?[] { null, "", "destination" })
        {
            try
            {
                entry.Invoke(null, [name]);
            }
            catch (TargetInvocationException error) when (error.InnerException is ArgumentException raised &&
                raised.GetType() == exception && raised.ParamName == name)
            {
                continue;
            }
            throw new InvalidOperationException($"Unexpected fault or parameter name for {method}.");
        }
        var instructions = throwMethods.Single(candidate => candidate.Name == method).Body.Instructions;
        var throwPc = instructions.IndexOf(instructions.Single(site => site.OpCode.Code == Code.Throw));
        var output = Path.Combine(root, method);
        Directory.CreateDirectory(output);
        var proof = Path.Combine(output, "Proof.lean");
        File.WriteAllText(proof, $$"""
            import Extracted
            import CIL.Safety.SymbolicExecution
            import CIL.Safety.HeapObjectFacts

            /-! The parameter name may be null or any well-formed object reference. -/

            namespace ExampleProof
            open CIL.Safety

            /-- The fault type and location are independent of the parameter name. -/
            theorem correctness (memory : Memory) (name : ManagedReference)
                (formed : formObject memory name = .ok (.object name)) :
                ∃ fuel, invoke Extracted.program fuel 0 [.object name] memory =
                  .error ⟨0, {{throwPc}}, .thrown .{{fault}}⟩ := by
              cil_checked_steps [formed]
            #print axioms correctness

            end ExampleProof

            """);
        // Scalar and x64 can bind the CoreLib constructor. ARM64 exercises the fold itself.
        queue.Add(new($"Throws::{method}(string)", proof, Path.Combine(output, "Verified"), Profile: "arm64-advsimd"),
            () => Console.WriteLine($"PASS parameter name and exception type for {method} on ARM64"));
    }

    foreach (var (mutation, method, marker) in new[]
    {
        ("swapped", "ThrowDestination", "Unsupported exception constructor"),
        ("null-message", "ThrowDestination", "Unsupported exception constructor"),
        ("integer", "ThrowLength", "Unsupported exception constructor"),
        ("local", "ThrowLength", "Unsupported exception constructor"),
        ("address", "ThrowLength", "Unsupported exception constructor"),
        ("interior-branch", "ThrowDestination", "Branch into a folded throw"),
        ("head-branch", "ThrowLength", "")
    })
    {
        var output = Path.Combine(root, "Named-" + mutation);
        Directory.CreateDirectory(output);
        File.Delete(Path.Combine(output, "Extracted.lean"));
        var dll = Path.Combine(output, "Examples.dll");
        using (var module = ModuleDefinition.ReadModule(assembly))
        {
            var target = module.GetType("Examples.Throws").Methods.Single(candidate => candidate.Name == method);
            var code = target.Body.Instructions;
            var il = target.Body.GetILProcessor();
            var (message, name) = method == "ThrowDestination" ? (code[0], code[1]) : (code[1], code[0]);
            if (code.Count != 4 || message.OpCode.Code != Code.Ldstr || name.OpCode.Code != Code.Ldarg_0)
            {
                throw new InvalidOperationException($"Unexpected compiled named throw in {method}");
            }
            switch (mutation)
            {
                case "swapped":
                    il.Replace(message, il.Create(OpCodes.Ldarg_0));
                    il.Replace(name, il.Create(OpCodes.Ldstr, (string)message.Operand));
                    break;
                case "null-message":
                    il.Replace(message, il.Create(OpCodes.Ldnull));
                    break;
                case "integer":
                    target.Parameters[0].ParameterType = module.TypeSystem.Int32;
                    break;
                case "local":
                    target.Body.Variables.Add(new VariableDefinition(module.TypeSystem.String));
                    target.Body.InitLocals = true;
                    il.Replace(name, il.Create(OpCodes.Ldloc_0));
                    break;
                case "address":
                    il.Replace(name, il.Create(OpCodes.Ldarga_S, target.Parameters[0]));
                    break;
                case "interior-branch":
                    il.InsertBefore(code[0], il.Create(OpCodes.Br, name));
                    il.InsertBefore(code[0], il.Create(OpCodes.Ldstr, "entered"));
                    break;
                case "head-branch":
                    il.InsertBefore(code[0], il.Create(OpCodes.Br, code[0]));
                    break;
            }
            module.Write(dll);
        }
        var parameter = mutation == "integer" ? "int" : "string";
        var result = Execute(Extract("extract", dll, "Examples", $"Throws::{method}({parameter})", output,
            "arm64-advsimd"));
        if (mutation == "head-branch")
        {
            if (result.Code != 0)
            {
                throw new InvalidOperationException("Refused a branch to a named throw: " + result.Output);
            }
            Run(["lake", "env", "lean", Path.Combine(output, "Extracted.lean")], cwd: verification.CheckoutPackage());
            Console.WriteLine("PASS a branch to the parameter load that starts a named throw keeps its fold");
            continue;
        }
        if (result.Code != 1 || File.Exists(Path.Combine(output, "Extracted.lean")) ||
            !result.Output.Contains(marker, StringComparison.Ordinal))
        {
            throw new InvalidOperationException($"Incorrect named throw rejection: {mutation}\n{result.Output}");
        }
        Console.WriteLine("PASS rejection of named throw: " + mutation);
    }
}

// ArgumentException(string) reads no resource, so a null message binds as well as a literal one.
void CheckArgumentMessages()
{
    foreach (var (name, literal) in new[] { ("ArgumentMessage", true), ("ArgumentNullMessage", false) })
    {
        using var image = ModuleDefinition.ReadModule(assembly);
        var method = image.GetType("Examples.Throws").Methods.Single(candidate => candidate.Name == "Message");
        method.Name = name;
        var il = method.Body.GetILProcessor();
        var site = method.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Newobj);
        if (site.Previous.OpCode.Code != Code.Ldstr)
            throw new InvalidOperationException("Unexpected compiled message: " + site.Previous);
        var original = (MethodReference)site.Operand;
        var owner = new TypeReference("System", nameof(ArgumentException), image, original.DeclaringType.Scope);
        site.Operand = new MethodReference(original.Name, original.ReturnType, owner)
        {
            HasThis = true, Parameters = { new ParameterDefinition(image.TypeSystem.String) }
        };
        if (!literal) il.Replace(site.Previous, il.Create(OpCodes.Ldnull));
        var output = Path.Combine(root, name);
        Directory.CreateDirectory(output);
        var dll = Path.Combine(output, "Examples.dll");
        image.Write(dll);
        var compiled = Assembly.Load(File.ReadAllBytes(dll)).GetType("Examples.Throws")!.GetMethod(name)!;
        if (!Equals(compiled.Invoke(null, [0u]), 0u))
            throw new InvalidOperationException("Unexpected result of " + name);
        try
        {
            compiled.Invoke(null, [1u]);
            throw new InvalidOperationException("Expected an exception from " + name);
        }
        catch (TargetInvocationException error) when (error.InnerException?.GetType() == typeof(ArgumentException)) { }
        queue.Add(new($"Throws::{name}(uint)", At("Tests/ExceptionConstructor/Proof.lean"),
            Path.Combine(output, "Verified"), Theorem: "ExceptionConstructorProof.correctness", Assembly: dll),
            () => Console.WriteLine($"PASS {name}: every input runs the bound ArgumentException constructor"));
    }
}

// Percent raises ArgumentOutOfRangeException above 100 and otherwise calls a helper that raises ArgumentException, so
// one extraction holds two methods whose constructors need different dependency slices.
void CheckTwoOverloads()
{
    var output = Path.Combine(root, "TwoOverloads");
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    using (var image = ModuleDefinition.ReadModule(assembly))
    {
        var methods = image.GetType("Examples.Throws").Methods;
        var percent = methods.Single(candidate => candidate.Name == "Percent").Body;
        var helper = methods.Single(candidate => candidate.Name == "ThrowDestination");
        var il = percent.GetILProcessor();
        var exit = percent.Instructions[^1];
        il.InsertBefore(exit, il.Create(OpCodes.Ldstr, "value"));
        il.InsertBefore(exit, il.Create(OpCodes.Call, helper));
        image.Write(dll);
    }
    var compiled = Assembly.Load(File.ReadAllBytes(dll)).GetType("Examples.Throws")!.GetMethod("Percent")!;
    foreach (var (value, raised) in new[]
    {
        (0u, typeof(ArgumentException)), (100u, typeof(ArgumentException)), (101u, typeof(ArgumentOutOfRangeException))
    })
    {
        try
        {
            compiled.Invoke(null, [value]);
        }
        catch (TargetInvocationException error) when (error.InnerException?.GetType() == raised)
        {
            continue;
        }
        throw new InvalidOperationException($"Expected {raised.Name} for {value}.");
    }
    queue.Add(new("Throws::Percent(uint)", At("Tests/ExceptionConstructor/TwoOverloads.lean"),
        Path.Combine(output, "Verified"), Theorem: "TwoOverloadsProof.correctness", Assembly: dll),
        () => Console.WriteLine("PASS two overloads in two methods run their own CoreLib constructors"));
}

// The dependency slices define no System.Runtime base of a pinned type except System.Object, and no primitive. Two
// constructions bind in a method that names neither. Otherwise they keep folds that Lean accepts.
void CheckNamedTypes()
{
    const int First = 200;
    foreach (var (name, bound) in new[]
    {
        ("enum", false), ("declared-exception", false), ("primitive-array", false), ("derived-exception", true)
    })
    {
        var output = Path.Combine(root, "Named-types-" + name);
        Directory.CreateDirectory(output);
        var dll = Path.Combine(output, "Examples.dll");
        int[] throws;
        using (var image = ModuleDefinition.ReadModule(assembly))
        {
            var methods = image.GetType("Examples.Throws").Methods;
            var percent = methods.Single(candidate => candidate.Name == "Percent").Body;
            var argument = methods.Single(candidate => candidate.Name == "ThrowDestination").Body.Instructions
                .Single(site => site.OpCode.Code == Code.Newobj).Operand;
            var il = percent.GetILProcessor();
            var entry = percent.Instructions[0];
            foreach (var instruction in new[]
            {
                il.Create(OpCodes.Ldarg_0), il.Create(OpCodes.Ldc_I4, First), il.Create(OpCodes.Ble_Un, entry),
                il.Create(OpCodes.Ldstr, "message"), il.Create(OpCodes.Ldstr, "value"),
                il.Create(OpCodes.Newobj, (MethodReference)argument), il.Create(OpCodes.Throw)
            })
                il.InsertBefore(entry, instruction);

            var declared = image.GetType("Examples.ReaderException");
            if (name == "primitive-array")
            {
                il.InsertBefore(entry, il.Create(OpCodes.Ldc_I4_1));
                il.InsertBefore(entry, il.Create(OpCodes.Newarr, image.TypeSystem.Int32));
                il.InsertBefore(entry, il.Create(OpCodes.Pop));
            }
            else
            {
                var local = name == "enum" ? image.GetType("Examples.Signed32") : declared;
                if (name == "derived-exception")
                {
                    local = new TypeDefinition("Examples", "DerivedReaderException",
                        Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.Class, declared);
                    declared.Attributes &= ~Mono.Cecil.TypeAttributes.Sealed;
                    image.Types.Add(local);
                }
                percent.Variables.Add(new VariableDefinition(local));
                percent.InitLocals = true;
            }
            throws = [.. percent.Instructions.Index().Where(site => site.Item.OpCode.Code == Code.Throw)
                .Select(site => site.Index)];
            image.Write(dll);
        }
        var compiled = Assembly.Load(File.ReadAllBytes(dll)).GetType("Examples.Throws")!.GetMethod("Percent")!;
        foreach (var (value, raised) in new[]
        {
            (First + 1, typeof(ArgumentException)), (First, typeof(ArgumentOutOfRangeException))
        })
        {
            try
            {
                compiled.Invoke(null, [(uint)value]);
            }
            catch (TargetInvocationException error) when (error.InnerException?.GetType() == raised)
            {
                continue;
            }
            throw new InvalidOperationException($"Expected {raised.Name} for {value} beside {name}.");
        }
        var proof = Path.Combine(output, "Proof.lean");
        File.WriteAllText(proof, $$"""
            import Extracted
            import CIL.Runtime.ProgramEntry
            import CIL.Safety.Execution
            namespace ExampleProof
            open CIL CIL.Safety CIL.Runtime.Net11WinX64
            set_option maxRecDepth 65536

            private def initial :=
              ((Extracted.translation_valid.entry .net11WinX64).bind (·.initialMemory.toOption)).getD .empty
            private def raised (value : W32) :=
              match invoke Extracted.program 63 0 [.scalar (.i32 value)] initial with
              | .error fault => some fault
              | .ok _ => none

            /-- Each path raises its own exception. The program holds both CoreLib constructors when the
                constructions bind, and neither when they keep their folds. -/
            theorem correctness :
                raised {{First + 1}} = some ⟨0, {{throws[0]}}, .thrown .argument⟩ ∧
                raised {{First}} = some ⟨0, {{throws[1]}}, .thrown .argumentOutOfRange⟩ ∧
                [Core.ArgumentCtor.definition.token, Core.RangeCtor.definition.token].map
                  (Extracted.specializedMethods.map (·.closed.token)).contains =
                    [{{(bound ? "true, true" : "false, false")}}] := by
              refine ⟨?_, ?_, ?_⟩ <;> cil_kernel_rfl
            #print axioms correctness
            end ExampleProof

            """);
        queue.Add(new("Throws::Percent(uint)", proof, Path.Combine(output, "Verified"), Assembly: dll), () =>
            Console.WriteLine($"PASS constructions beside a named {name} {(bound ? "bind" : "keep their folds")}"));
    }
}

void CheckInterpolation()
{
    const int StringLimit = 0x3FFFFFDF;
    if (!Nethermind.LeanCIL.InterpolationSize.Fits(StringLimit - 32, 1) ||
        Nethermind.LeanCIL.InterpolationSize.Fits(StringLimit - 31, 1) ||
        Nethermind.LeanCIL.InterpolationSize.Fits(0, int.MaxValue))
        throw new InvalidOperationException("An interpolated string crossed the CoreCLR length bound.");
    const string CharacterSelector = "Throws::ThrowCharacter(char)";
    var throwCharacter = runtime.GetMethod("ThrowCharacter")!;
    foreach (var character in new[] { '\0', '\'', 'é', '\uD800', '\uFFFF' })
    {
        try
        {
            throwCharacter.Invoke(null, [character]);
            throw new InvalidOperationException("Expected an exception for the invalid character.");
        }
        catch (TargetInvocationException error) when (error.InnerException?.GetType() == typeof(ArgumentException))
        {
            continue;
        }
    }
    var instructions = throwMethods.Single(method => method.Name == throwCharacter.Name).Body.Instructions;
    var raisePc = instructions.IndexOf(instructions.Single(site => site.OpCode.Code == Code.Throw));
    var messagePc = instructions.IndexOf(instructions.Single(site =>
        site.Operand is MethodReference { Name: "ToStringAndClear" }));
    // Scalar and x64 run the CoreLib constructor on the allocated message.
    const string BoundTheorem = "InterpolatedMessageProof.correctness";
    foreach (var profile in new[] { "scalar", "x64-v3" })
        queue.Add(new(CharacterSelector, At("Tests/ExceptionConstructor/Interpolated.lean"),
            Path.Combine(root, throwCharacter.Name, profile, "Verified"), Theorem: BoundTheorem, Profile: profile),
            () => Console.WriteLine($"PASS constructed ArgumentException with its message for every char ({profile})"));

    // ARM64 has no runtime binding, so its throw names the type and keeps only the message allocation.
    var foldedOutput = Path.Combine(root, throwCharacter.Name, "arm64-advsimd");
    Directory.CreateDirectory(foldedOutput);
    var foldedProof = Path.Combine(foldedOutput, "Proof.lean");
    File.WriteAllText(foldedProof, $$"""
        import Extracted
        import CIL.Safety.Execution

        /-! The direct interpolated throw retains both the message allocation and the fault site. -/

        namespace ExampleProof
        open CIL.Safety

        /-- Every UTF-16 code unit raises ArgumentException at the original throw. -/
        theorem correctness (character : BitVec 16) :
            invoke Extracted.program 32 0 [.scalar (.i32 (character.zeroExtend 32))] Memory.empty =
              .error ⟨0, {{raisePc}}, .thrown .argument⟩ := by
          rfl
        #print axioms correctness

        /-- An explicit heap budget requires the unknown message size before the throw. -/
        theorem messageBudget (character : BitVec 16) (budget : Nat) :
            invoke Extracted.program 32 0 [.scalar (.i32 (character.zeroExtend 32))]
              { Memory.empty with heapBudget := some budget } =
                .error ⟨0, {{messagePc}}, .unsupported "Unmodelled string size under a heap budget"⟩ := by
          rfl
        #print axioms messageBudget

        end ExampleProof

        """);
    queue.Add(new(CharacterSelector, foldedProof, Path.Combine(foldedOutput, "Verified"), Profile: "arm64-advsimd"),
        () => Console.WriteLine("PASS direct interpolated ArgumentException for every char on ARM64"));

    foreach (var (mutation, marker) in new[]
    {
        ("literal-length", "Unsupported use of an interpolated string handler"),
        ("wrong-handler-local", "Rejected external call"),
        ("boolean-hole", "Unsupported use of an interpolated string handler"),
        ("long-hole", "Invalid interpolated value stack type"),
        ("long-load", "Invalid interpolated value stack type"),
        ("object-load", "Invalid interpolated value stack type"),
        ("other-exception", "Unsupported exception constructor")
    })
    {
        var output = Path.Combine(root, "Reject-" + mutation);
        Directory.CreateDirectory(output);
        var dll = Path.Combine(output, "Examples.dll");
        using (var module = ModuleDefinition.ReadModule(assembly))
        {
            var body = module.GetType("Examples.Throws").Methods
                .Single(method => method.Name == throwCharacter.Name).Body;
            var sites = body.Instructions;
            if (mutation == "literal-length")
            {
                var handler = sites.Single(site => site.OpCode.Code == Code.Call &&
                    site.Operand is MethodReference { Name: ".ctor" });
                var oversized = Instruction.Create(OpCodes.Ldc_I4, int.MaxValue);
                body.GetILProcessor().Replace(handler.Previous.Previous, oversized);
            }
            else if (mutation == "wrong-handler-local")
            {
                var receiver = (VariableDefinition)sites.First(site =>
                    site.OpCode.Code is Code.Ldloca or Code.Ldloca_S).Operand;
                receiver.VariableType = module.TypeSystem.Int32;
            }
            else if (mutation is "boolean-hole" or "long-hole")
            {
                var append = sites.Select(site => site.Operand).OfType<GenericInstanceMethod>()
                    .Single(method => method.Name == "AppendFormatted");
                append.GenericArguments[0] = mutation == "boolean-hole"
                    ? module.TypeSystem.Boolean : module.TypeSystem.Int64;
            }
            else if (mutation == "long-load")
            {
                var load = sites.Single(site => site.OpCode.Code == Code.Ldarg_0);
                body.GetILProcessor().Replace(load, Instruction.Create(OpCodes.Ldc_I8, 0L));
            }
            else if (mutation == "object-load")
            {
                body.Method.Parameters[0].ParameterType = module.TypeSystem.String;
            }
            else
            {
                var constructor = (MethodReference)sites.Single(site => site.OpCode.Code == Code.Newobj).Operand;
                constructor.DeclaringType = new TypeReference("System", "FormatException", module,
                    constructor.DeclaringType.Scope);
            }
            module.Write(dll);
        }
        var selector = mutation == "object-load" ? "Throws::ThrowCharacter(string)" : CharacterSelector;
        var result = Execute(Extract("extract", dll, "Examples", selector, output));
        if (result.Code == 0 || File.Exists(Path.Combine(output, "Extracted.lean")) ||
            !result.Output.Contains(marker, StringComparison.Ordinal))
        {
            throw new InvalidOperationException($"Unexpected result for {mutation}: {result.Output}");
        }
        Console.WriteLine($"PASS rejection of {mutation}");
    }
}

// Compare the exception type and throw site with the compiled method.
foreach (var (name, selector, inputs) in new (string, string, uint[][])[]
{
    ("Null", "Throws::Null(uint)", [[0], [1]]),
    ("Quotient", "Throws::Quotient(uint,uint)", [[7, 2], [7, 0], [0, 0], [uint.MaxValue, 1]]),
    ("Percent", "Throws::Percent(uint)", [[0], [100], [101], [uint.MaxValue]]),
    ("Inner", "Throws::Inner(uint)", [[0], [1]]),
    ("Message", "Throws::Message(uint)", [[0], [1]]),
    ("NamedArgument", "Throws::NamedArgument(uint)", [[0], [1]]),
    ("ArgumentInner", "Throws::ArgumentInner(uint)", [[0], [1]]),
    ("ActualValue", "Throws::ActualValue(uint)", [[0], [1]])
})
{
    var folder = Path.Combine(root, name);
    Run(Extract("extract", assembly, "Examples", selector, folder));
    var extracted = Path.Combine(folder, "Extracted.lean");
    var source = File.ReadAllText(extracted);
    var entry = throwMethods.Single(candidate => candidate.Name == name);
    var hasConstructorProof = name is "ActualValue" or "ArgumentInner" or "Inner" or "Message" or "NamedArgument";
    var boundConstructor = hasConstructorProof || name == "Percent";
    var method = name is "Null" or "Quotient" ? 1 : 0;
    var owner = method == 0 ? entry : ((MethodReference)entry.Body.Instructions
        .Single(instruction => instruction.OpCode.Code == Code.Call).Operand).Resolve();
    var body = owner.Body.Instructions;
    var pc = body.IndexOf(body.Single(instruction => instruction.OpCode.Code == Code.Throw));
    if (boundConstructor)
    {
        if (!source.Contains("def program : Program := boundPackage.methods", StringComparison.Ordinal) ||
            source.Contains("cil_decoded_method method0", StringComparison.Ordinal))
            throw new InvalidOperationException("Expected the physical constructor program");
    }
    else if (!IsDecodedMethod(source, method)) throw new InvalidOperationException($"Expected decoded {owner.FullName}");
    if (name == "Null")
    {
        var obligation = $"method{method}_features_validated";
        source = NarrowEvidence(source, obligation);
        var control = Path.Combine(folder, "EvidenceControl.lean");
        File.WriteAllText(control, source);
        controls.Add(control, "PASS exact null-throw evidence control", obligation);
        foreach (var opcode in new[] { 20, 122 })
        {
            var before = $"opcode := {opcode}, operand := .none";
            if (!source.Contains(before, StringComparison.Ordinal))
                throw new InvalidOperationException("Missing null-throw operand: " + opcode);
            var forgedOperand = Path.Combine(folder, $"Operand-{opcode}.lean");
            var rawPc = opcode == 122 ? pc : pc - 1;
            File.WriteAllText(forgedOperand, ForgeClosedCode(source, method,
                $$"""modify {{rawPc}} (fun raw => { raw with operand := .integer 0 })"""));
            rejected.Add(forgedOperand, "PASS null-throw operand forgery rejected: " + opcode,
                "Extraction.FeatureFlowValid", FeatureObligation(method), "is false");
        }
    }

    if (name == "Quotient")
    {
        var ctorPc = body.IndexOf(body.Single(site => site.OpCode.Code == Code.Newobj));
        var obligation = FeatureObligation(method);
        var evidence = NarrowEvidence(source, $"method{method}_features_validated");
        var control = Path.Combine(folder, "ConstructorControl.lean");
        File.WriteAllText(control, evidence);
        controls.Add(control, "PASS compiled exception constructor signature", $"method{method}_features_validated");
        foreach (var (changed, field) in new[]
        {
            ("vararg", "declared.convention := 0x25"),
            ("explicit-this", "declared.convention := 0x60"),
            ("result", "declared.returnType := .primitive .int32"),
            ("generic-arity", "method.genericArity := 1")
        })
        {
            var changedFile = Path.Combine(folder, $"Constructor-{changed}.lean");
            File.WriteAllText(changedFile, ForgeClosedCode(evidence, method, $$"""
                modify {{ctorPc}} (fun raw => { raw with operand := match raw.operand with
                  | .call site => .call { site with {{field}} }
                  | operand => operand })
                """));
            rejected.Add(changedFile, $"PASS altered {changed} exception constructor rejected",
                "Extraction.FeatureFlowValid", obligation, "is false");
        }
    }

    string? label = null;
    var claims = inputs.Select(input =>
    {
        string outcome;
        try { outcome = $".ok [.scalar (.i32 {(uint)runtime.GetMethod(name)!.Invoke(null, [.. input.Cast<object>()])!})]"; }
        catch (TargetInvocationException error)
        {
            label = ExceptionMember(error.InnerException!);
            outcome = $".error \u27e8{method}, {pc}, .thrown .{label}\u27e9";
        }
        var args = string.Join(", ", input.Select(v => $".scalar (.i32 {v})"));
        if (boundConstructor)
            return $"(Extracted.translation_valid.invoke .net11WinX64 66 [{args}]).map " +
                $"(fun loaded => loaded.map (·.map Prod.snd)) = some (.ok ({outcome}))";
        return $"(CIL.Safety.invoke Extracted.program 64 0 [{args}] CIL.Safety.Memory.empty).map Prod.snd = {outcome}";
    }).ToList();
    if (label is null) throw new InvalidOperationException($"No runtime input reached the throw in {name}");
    var nullLoads = body.Select((site, index) => (site, index)).Where(item => item.site.OpCode.Code == Code.Ldnull);
    var nullEquations = string.Join('\n', nullLoads.Select(item => boundConstructor
        ? $"example : Extracted.method{method}.code[{item.index}]? = some .ldnull := by cil_kernel_rfl"
        : $"example : Extracted.method{method}.code[{item.index}]? = some .ldnull := " +
        $"Extracted.method{method}_instruction{item.index}"));
    var raisedInstruction = name == "Null" ? ".throw" : $"(.throw (some .{label}))";
    var throwSite = boundConstructor
        ? $"example : (Extracted.program[{method}]? >>= fun m => m.code[{pc}]?) = some .throw := by cil_kernel_rfl"
        : $"example : Extracted.method{method}.code[{pc}]? = some {raisedInstruction} := Extracted.method{method}_instruction{pc}";
    var entryCheck = name switch
    {
        "Null" => "example : (Extracted.translation_valid.entry .portable).map (·.methods) = some Extracted.program := by cil_kernel_rfl",
        _ => ""
    };
    var proof = Path.Combine(folder, "BoundaryProof.lean");
    // Both theorems share the elaborated extraction and receive separate audits.
    var proofHeader = hasConstructorProof ? "import CIL.Safety.Execution\n" + constructorProof :
        "import Extracted\nimport CIL.Safety.Execution";
    File.WriteAllText(proof, $$"""
        {{proofHeader}}
        namespace ExampleProof
        {{entryCheck}}
        {{nullEquations}}
        {{throwSite}}
        theorem correctness :
          {{string.Join(" \u2227\n  ", claims)}} := by
          repeat' first | apply And.intro | {{(boundConstructor ? "cil_kernel_rfl" : "rfl")}}
        #print axioms correctness
        end ExampleProof
        """);
    queue.Add(new(selector, proof, Path.Combine(root, name + "-Verified")), () =>
        Console.WriteLine($"PASS {name}: {claims.Count} runtime comparisons, {label} located at method {method} pc {pc}"));

    if (!boundConstructor)
    {
        // The decoder fixes the raised type, so a forged one fails the kernel's comparison with the decoding; a
        // `throw` outside a fold also fails the feature certificate, independently of the instruction lemma.
        var forgedLabel = label == "invalidOperation" ? "divideByZero" : "invalidOperation";
        var raisedType = $"fun _ => .throw (some .{forgedLabel})";
        var forged = ForgeDecodedInstruction(source, method, pc, raisedType);
        // The complete extraction, since the null case narrows `source` to its feature obligation.
        var complete = File.ReadAllText(extracted);
        var decodedControl = Path.Combine(root, name + "-decoded-code.lean");
        File.WriteAllText(decodedControl, DecodedCode(complete, method));
        controls.Add(decodedControl, $"PASS {name}: decoded code control", $"method{method}_decoded_code");
        var decoded = Path.Combine(root, name + "-forged-decoded.lean");
        File.WriteAllText(decoded, DecodedCode(ForgeDecodedInstruction(complete, method, pc, raisedType), method));
        rejected.Add(decoded, $"PASS {name}: forged raised type rejected by the decoded code",
            DecodedCodeEquation(method), "is false");
        if (name == "Null")
        {
            var mutated = Path.Combine(root, name + "-forged.lean");
            File.WriteAllText(mutated, forged);
            rejected.Add(mutated, $"PASS {name}: forged raised type rejected by the feature certificate",
                "Extraction.FeatureFlowValid", FeatureObligation(method), "is false");
        }
    }
    if (boundConstructor)
    {
        using var translated = ModuleDefinition.ReadModule(assembly);
        var translatedMethod = translated.GetType("Examples.Throws").Methods.Single(candidate => candidate.Name == name);
        foreach (var literal in translatedMethod.Body.Instructions.Where(site => site.OpCode.Code == Code.Ldstr))
            literal.Operand = (string)literal.Operand switch
            {
                "value" => "valeur",
                "must not exceed 100" => "La valeur dépasse la limite.",
                "invalid value" => "valeur non valide",
                var text => throw new InvalidOperationException("Untranslated exception literal: " + text)
            };
        var image = Path.Combine(folder, "Examples.dll");
        translated.Write(image);
        queue.Add(new(selector, proof, Path.Combine(root, name + "-Translated"), Assembly: image), () =>
            Console.WriteLine($"PASS {name}: the same boundary proof checks with translated exception literals"));

        if (hasConstructorProof)
        {
            foreach (var (suffix, path) in new[] { ("", assembly), ("-Translated", image) })
                queue.Add(new(selector, proof,
                    Path.Combine(root, name + "-All" + suffix), Theorem: "ExceptionConstructorProof.correctness",
                    Assembly: path), () => Console.WriteLine($"PASS {name}: every input and getter completion{suffix}"));
            continue;
        }

        var rawProof = CompiledPercentProof(folder);
        foreach (var (suffix, assemblyPath) in new[] { ("", assembly), ("-Translated", image) })
        {
            queue.Add(new(selector, At("Examples/Proofs/Percent.lean"),
                Path.Combine(root, "Percent-Managed" + suffix), Theorem: "ExampleProof.correctness",
                Assembly: assemblyPath), () => Console.WriteLine("PASS Percent: managed entry from empty storage" + suffix));
            queue.Add(new(selector, At("Examples/Proofs/Percent.lean"),
                Path.Combine(root, "Percent-ZeroBudget" + suffix), Theorem: "ExampleProof.zeroBudget",
                Assembly: assemblyPath), () => Console.WriteLine("PASS Percent: zero quota fails at newobj" + suffix));
            queue.Add(new(selector, rawProof, Path.Combine(root, "Percent-Raw" + suffix),
                Theorem: "CompiledPercent.verified", Assembly: assemblyPath),
                () => Console.WriteLine(
                    "PASS Percent: decoded caller and CoreLib exception path at every heap quota" + suffix));
        }
        CheckPercentVariants(translated, translatedMethod, selector);
    }

    if (name == "Null")
    {
        var nullPc = body.IndexOf(body.First(site => site.OpCode.Code == Code.Ldnull));
        var erased = Path.Combine(root, name + "-erased-null.lean");
        File.WriteAllText(erased, ForgeDecodedInstruction(source, method, nullPc, "fun _ => .nop"));
        rejected.Add(erased, $"PASS {name}: erasing the null load rejected",
            "Extraction.FeatureFlowValid", FeatureObligation(method), "is false");
        var nonNull = Path.Combine(root, name + "-non-null.lean");
        const string nullLoad = "opcode := 20, operand := .none";
        if (!source.Contains(nullLoad, StringComparison.Ordinal))
            throw new InvalidOperationException("Missing null constructor argument");
        var changed = """
            map (fun raw => if raw.opcode == 20 then
              { raw with opcode := 114, operand := .text "not null" } else raw)
            """.ReplaceLineEndings(" ");
        File.WriteAllText(nonNull, ForgeClosedCode(source, method, changed));
        rejected.Add(nonNull, $"PASS {name}: non-null constructor operand rejected",
            "Extraction.FeatureFlowValid", FeatureObligation(method), "is false");
    }
}

queue.Flush();
controls.Check(replay: false);
rejected.Check();

// Exercise stack-based throws, constructor signatures and control flow in compiled images.
foreach (var (mutation, marker) in new[]
{
    ("handler", "Unsupported throw inside a protected range"),
    ("fault-clause", "Unsupported exception clause: fault"),
    ("handler-return", "ret inside an exception region"),
    ("no-throw", "Contract imports support call only, not callvirt, newobj or ldftn."),
    ("separated-null", ""),
    ("null-branch", ""),
    ("empty-throw-branch", "Invalid evaluation stack"),
    ("scalar-throw", "Throw requires an object on the evaluation stack"),
    ("interior-branch", "Branch into a folded throw"),
    ("non-exception", "Unsupported exception constructor"),
    ("dead-non-exception", ""),
    ("missing-constructor", "Unsupported exception constructor"),
    ("wrong-parameter", "Unsupported exception constructor"),
    ("instruction-only", "Unsupported exception constructor"),
    ("explicit-this", "Unsupported exception constructor"),
    ("vararg", "Unsupported exception constructor")
})
{
    var output = Path.Combine(root, "Reject-" + mutation);
    Directory.CreateDirectory(output);
    File.Delete(Path.Combine(output, "Extracted.lean"));
    var dll = Path.Combine(output, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var helper = module.GetType("Examples.Throws").Methods.Single(m => m.Name == "ThrowDivideByZero").Body;
        var code = helper.Instructions;
        var il = helper.GetILProcessor();
        if (code.Count != 2 || code[0].OpCode.Code != Code.Newobj || code[1].OpCode.Code != Code.Throw)
            throw new InvalidOperationException("Unexpected compiled throw helper");
        switch (mutation)
        {
            case "handler":
                var leave = il.Create(OpCodes.Ret);
                il.Append(il.Create(OpCodes.Pop));
                il.Append(il.Create(OpCodes.Leave, leave));
                il.Append(leave);
                helper.ExceptionHandlers.Add(new ExceptionHandler(ExceptionHandlerType.Catch)
                {
                    TryStart = code[0], TryEnd = code[2], HandlerStart = code[2], HandlerEnd = leave,
                    CatchType = module.ImportReference(typeof(Exception))
                });
                break;
            case "fault-clause":
                var resumed = il.Create(OpCodes.Ret);
                il.Append(il.Create(OpCodes.Endfinally));
                il.Append(resumed);
                helper.ExceptionHandlers.Add(new ExceptionHandler(ExceptionHandlerType.Fault)
                {
                    TryStart = code[0], TryEnd = code[2], HandlerStart = code[2], HandlerEnd = resumed
                });
                break;
            case "handler-return":
                il.Append(il.Create(OpCodes.Pop));
                il.Append(il.Create(OpCodes.Ret));
                helper.ExceptionHandlers.Add(new ExceptionHandler(ExceptionHandlerType.Catch)
                {
                    TryStart = code[0], TryEnd = code[2], HandlerStart = code[2], HandlerEnd = null,
                    CatchType = module.ImportReference(typeof(Exception))
                });
                break;
            case "no-throw":
                il.Replace(code[1], il.Create(OpCodes.Pop));
                il.Append(il.Create(OpCodes.Ret));
                break;
            case "separated-null":
                il.Replace(code[0], il.Create(OpCodes.Ldnull));
                il.InsertBefore(code[1], il.Create(OpCodes.Nop));
                break;
            case "null-branch":
                il.Replace(code[0], il.Create(OpCodes.Ldnull));
                var targetThrow = code[1];
                il.InsertBefore(targetThrow, il.Create(OpCodes.Br_S, targetThrow));
                il.InsertBefore(targetThrow, il.Create(OpCodes.Nop));
                break;
            case "empty-throw-branch":
                var deadLoad = il.Create(OpCodes.Ldnull);
                il.Replace(code[0], deadLoad);
                il.InsertBefore(deadLoad, il.Create(OpCodes.Br, code[1]));
                break;
            case "scalar-throw":
                il.Replace(code[0], il.Create(OpCodes.Ldc_I4_1));
                break;
            case "non-exception":
            case "dead-non-exception":
            case "missing-constructor":
            case "wrong-parameter":
            case "instruction-only":
            {
                var original = (MethodReference)code[0].Operand;
                var typeName = mutation switch
                {
                    "non-exception" or "dead-non-exception" => "Object",
                    "instruction-only" => "InvalidCastException",
                    _ => "DivideByZeroException"
                };
                var type = new TypeReference("System", typeName, module, original.DeclaringType.Scope);
                var constructor = new MethodReference(".ctor", module.TypeSystem.Void, type) { HasThis = true };
                code[0].Operand = constructor;
                if (mutation is "missing-constructor" or "wrong-parameter")
                {
                    var creation = code[0];
                    for (int n = 0; n < (mutation == "missing-constructor" ? 2 : 1); n++)
                    {
                        constructor.Parameters.Add(new ParameterDefinition(mutation == "missing-constructor" ? module.TypeSystem.String : module.TypeSystem.Int32));
                        il.InsertBefore(creation, il.Create(OpCodes.Ldstr, "message"));
                    }
                }
                if (mutation == "dead-non-exception")
                {
                    var returned = il.Create(OpCodes.Ret);
                    il.InsertBefore(code[0], il.Create(OpCodes.Br, returned));
                    il.Append(returned);
                }
                break;
            }
            case "explicit-this": ((MethodReference)code[0].Operand).ExplicitThis = true; break;
            case "vararg": ((MethodReference)code[0].Operand).CallingConvention = MethodCallingConvention.VarArg; break;
            case "interior-branch":
                il.InsertBefore(code[0], il.Create(OpCodes.Br, code[1]));
                il.InsertBefore(code[0], il.Create(OpCodes.Ldnull));
                break;
        }
        module.Write(dll);
    }
    if (mutation is "non-exception" or "missing-constructor" or "separated-null" or "null-branch")
    {
        var expected = mutation switch
        {
            "separated-null" or "null-branch" => "System.NullReferenceException",
            "non-exception" => "System.Runtime.CompilerServices.RuntimeWrappedException",
            _ => "System.MissingMethodException"
        };
        try
        {
            Assembly.Load(File.ReadAllBytes(dll)).GetType("Examples.Throws")!.GetMethod("Quotient")!.Invoke(null, [1u, 0u]);
            throw new InvalidOperationException("The runtime fixture unexpectedly returned: " + mutation);
        }
        catch (TargetInvocationException error) when (error.InnerException?.GetType().FullName == expected) { }
        Console.WriteLine($"PASS runtime throws {expected} for {mutation}");
    }
    var result = Execute(Extract("extract", dll, "Examples", "Throws::Quotient(uint,uint)", output));
    if (mutation is "separated-null" or "null-branch")
    {
        if (result.Code != 0) throw new InvalidOperationException(result.Output);
        var proof = Path.Combine(output, "StackThrow.lean");
        int throwPc = mutation == "separated-null" ? 2 : 3;
        File.WriteAllText(proof, $$"""
            import Extracted
            import CIL.Safety.Execution
            namespace ExampleProof
            theorem correctness :
                (CIL.Safety.invoke Extracted.program 64 0 [.scalar (.i32 1), .scalar (.i32 0)]
                  CIL.Safety.Memory.empty).map Prod.snd = .error ⟨1, {{throwPc}}, .thrown .nullReference⟩ := by
              decide +kernel
            #print axioms correctness
            end ExampleProof
            """);
        queue.Add(new("Throws::Quotient(uint,uint)", proof, Path.Combine(root, mutation + "-Verified"),
            Assembly: dll), () => Console.WriteLine("PASS stack-based null throw: " + mutation));
        continue;
    }
    if (mutation == "dead-non-exception")
    {
        if (result.Code != 0) throw new InvalidOperationException("Unreachable unsupported throw blocked extraction: " + result.Output);
        Run(["lake", "env", "lean", Path.Combine(output, "Extracted.lean")], cwd: verification.CheckoutPackage());
        Console.WriteLine("PASS unreachable unsupported throw stays excluded and its certificate checks");
        continue;
    }
    if (result.Code != 1 || File.Exists(Path.Combine(output, "Extracted.lean")) ||
        File.Exists(Path.Combine(output, "verified.json")) || !result.Output.Contains(marker))
        throw new InvalidOperationException("Incorrect throw rejection: " + mutation + "\n" + result.Output);
    Console.WriteLine("PASS rejection: " + mutation);
}
// A bound constructor package rewrites only its own call sites, so another System.Runtime TypeRef
// (such as FaultSlot.Error or an exception catch handler) must be refused at extraction rather than
// emitting a constructor package that Lean rejects.
const string guardedSelector = "Examples.Throws::Guarded(System.UInt32,System.UInt32[],Examples.FaultSlot)";
var guardedRejectedOutput = Path.Combine(root, "Guarded-Rejected");
var guardedRejected = Execute(Extract("extract", assembly, "Examples", guardedSelector, guardedRejectedOutput));
if (guardedRejected.Code != 1 || File.Exists(Path.Combine(guardedRejectedOutput, "Extracted.lean")) ||
    !guardedRejected.Output.Contains("Rejected external call", StringComparison.Ordinal))
    throw new InvalidOperationException(
        "Guarded method with non-constructor System.Runtime references was not rejected at extraction:\n" +
        guardedRejected.Output);
Console.WriteLine("PASS Guarded: non-constructor System.Runtime references refuse constructor binding at extraction");
queue.Flush();
Console.WriteLine("PASS folded throws, located faults, runtime comparisons, forged types and exact-pattern rejection");

static string CompiledPercentProof(string folder)
{
    // Single-file consumer proofs carry their fixture declarations alongside the generated Extracted module.
    string[] modules = ["Tests.PercentRuntime.Source",
        "Tests.PercentRuntime.Program", "Tests.PercentRuntime.Startup", "Tests.PercentRuntime", "Tests.CompiledPercent.Proof"];
    var imports = new SortedSet<string>(StringComparer.Ordinal);
    var declarations = new List<string>();
    foreach (var module in modules)
    {
        foreach (var line in File.ReadLines(At(module.Replace('.', '/') + ".lean")))
        {
            if (line.StartsWith("import ", StringComparison.Ordinal))
            {
                if (!modules.Contains(line[7..])) imports.Add(line);
            }
            else declarations.Add(line);
        }
        declarations.Add("");
    }
    var path = Path.Combine(folder, "CompiledPercent.lean");
    File.WriteAllLines(path, imports.Concat(declarations));
    return path;
}

void CheckPercentVariants(ModuleDefinition image, MethodDefinition method, string selector)
{
    const string bounded = """
        def bounded : OutcomeContract W32 W32 where
          args value := [.scalar (.i32 value)]
          results result := [.scalar (.i32 result)]
          pre _ _ := True
          footprint _ := []
          post value _ _ result := result = value
          raises value _ := if value ≤ 100 then none else some (.runtime .argumentOutOfRange)
        """;
    // Preserve both translated ldstr operands and the constructor signature. Change only the exception class.
    var site = method.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Newobj);
    var original = (MethodReference)site.Operand;
    var throwPc = method.Body.Instructions.IndexOf(
        method.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Throw));
    string Retyped(Type raised)
    {
        var owner = new TypeReference("System", raised.Name, image, original.DeclaringType.Scope);
        var replacement = new MethodReference(original.Name, original.ReturnType, owner) { HasThis = original.HasThis };
        foreach (var parameter in original.Parameters)
            replacement.Parameters.Add(new ParameterDefinition(parameter.ParameterType));
        site.Operand = replacement;
        var changed = Path.Combine(root, $"Percent-{raised.Name}.dll");
        image.Write(changed);
        var invoked = Assembly.Load(File.ReadAllBytes(changed)).GetType("Examples.Throws")!.GetMethod("Percent")!;
        try { invoked.Invoke(null, [101u]); throw new InvalidOperationException("Expected " + raised.Name); }
        catch (TargetInvocationException error) when (error.InnerException?.GetType() == raised) { }
        return changed;
    }

    // ArgumentException(string, string) runs its CoreLib body, so the raised object refutes the range contract.
    var argument = Retyped(typeof(ArgumentException));
    var refuted = Path.Combine(root, "RetypedPercent.lean");
    File.WriteAllText(refuted, $$"""
        import Extracted
        import CIL.Runtime.EntryContract
        import CIL.Safety.Imports
        namespace ExampleProof
        open CIL CIL.Safety
        {{bounded}}
        private def image := (Extracted.translation_valid.entry .net11WinX64).getD (.translated [] [])
        private def memory := image.initialMemory.toOption.getD Memory.empty

        theorem correctness :
            bounded.RefutedAtEntryCLR Extracted.program 0 Extracted.translation_valid .net11WinX64 := by
          refine ⟨image, memory, by cil_kernel_rfl, by cil_kernel_rfl, by decide, ?_⟩
          intro extra
          apply OutcomeContract.RefutedCLR.of_fault (input := (101 : W32)) (initial := memory)
            (observed := 66) (fault := ⟨0, {{throwPc}}, .thrown .argument⟩)
          · exact ⟨rfl, trivial⟩
          · decide
          · apply invoke_extend (base := image.methods) ⟨extra, rfl⟩ _ _ _ _ _
            · intro fault wrong
              cases wrong
              decide
            · cil_kernel_rfl
          · have above : ¬ ((101 : W32) ≤ 100) := by decide
            simp only [OutcomeContract.ViolatesCLR, OutcomeContract.atStartup, bounded, ite_eq_right above]
            decide
        #print axioms correctness
        end ExampleProof
        """);
    verification.Verify(argument, "Examples", selector, refuted, Path.Combine(root, "Percent-Type-Refuted"));
    Console.WriteLine("PASS Percent: the bound ArgumentException constructor refutes the range contract");

    // ArgumentNullException(string, string) has no runtime binding, so its entry supplies no counterexample.
    var unboundImage = Retyped(typeof(ArgumentNullException));
    var unbound = Path.Combine(root, "UnboundPercent.lean");
    File.WriteAllText(unbound, """
        import Extracted
        import CIL.Runtime.EntryContract
        namespace ExampleProof
        open CIL CIL.Safety
        theorem correctness (c : OutcomeContract W32 W32) :
            ¬ c.RefutedAtEntryCLR Extracted.program 0 Extracted.translation_valid .net11WinX64 :=
          OutcomeContract.not_refuted_of_unbound (by cil_kernel_rfl)
        #print axioms correctness
        end ExampleProof
        """);
    queue.Add(new(selector, unbound, Path.Combine(root, "Percent-Type-Unbound"), Assembly: unboundImage),
        () => Console.WriteLine("PASS Percent: ArgumentNullException has no binding and supplies no counterexample"));

    site.Operand = original;
    var threshold = method.Body.Instructions.Single(instruction =>
        instruction.OpCode.Code == Code.Ldc_I4_S && Equals(instruction.Operand, (sbyte)100));
    threshold.Operand = (sbyte)101;
    var offByOne = Path.Combine(root, "Percent-OffByOne.dll");
    image.Write(offByOne);
    verification.VerifyContractVariant(assembly, "Examples", selector, Path.Combine(root, "Percent-Contract-Original"),
        offByOne, selector, Path.Combine(root, "Percent-OffByOne"), bounded, """
        theorem correctness :
            bounded.HoldsAtEntryCLR Extracted.program 0 Extracted.translation_valid .net11WinX64 :=
          ExampleProof.correctness
        """, """
        private def image := (Extracted.translation_valid.entry .net11WinX64).getD (.translated [] [])
        private def memory := image.initialMemory.toOption.getD Memory.empty

        theorem correctness :
            bounded.RefutedAtEntryCLR Extracted.program 0 Extracted.translation_valid .net11WinX64 := by
          refine ⟨image, memory, by cil_kernel_rfl, by cil_kernel_rfl, by decide, ?_⟩
          intro extra
          apply OutcomeContract.RefutedCLR.of_return (input := (101 : W32)) (initial := memory)
            (fuel := 66) (final := memory.enterActivation) (values := [.scalar (.i32 101)])
          · exact ⟨rfl, trivial⟩
          · apply invoke_extend (base := image.methods) ⟨extra, rfl⟩ _ _ _ _ _
            · intro fault impossible
              cases impossible
            · cil_kernel_rfl
          · trivial
        """, example: At("Examples/Proofs/Percent.lean"), imports: "import CIL.Runtime.EntryContract\nimport CIL.Safety.Imports");
    Console.WriteLine("PASS Percent: returning 101 refutes the packaged CLR contract at its first out-of-range input");
}
