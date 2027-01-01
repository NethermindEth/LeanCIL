#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ContractVariants.cs

using System.Buffers.Binary;
using Mono.Cecil;
using Mono.Cecil.Cil;

// Strings as opaque references, loaded literals and the results of string construction.
using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/Strings");
Directory.CreateDirectory(root);

foreach (var (source, entry) in new[]
{
    ("Examples/Proofs/StringValues.lean", "Strings::Pick(System.Boolean,System.String,System.String)"),
    ("Examples/Proofs/StringLabel.lean", "Strings::Relabel(Examples.Labelled,System.String)"),
    ("Examples/Proofs/StringLiterals.lean", "Strings::SameText()"),
    ("Examples/Proofs/StringDefault.lean", "Strings::OrNone(System.String)"),
    ("Examples/Proofs/StringEmpty.lean", "Strings::Empty()"),
    ("Examples/Proofs/StringFill.lean", "Strings::Stars(System.Int32)"),
    ("Examples/Proofs/StringCreate.lean", "Strings::Repeat(System.Int32,System.Char)")
})
{
    var proof = Path.GetFileNameWithoutExtension(source);
    verification.Verify(assembly, "Examples", entry, At(source), Path.Combine(root, proof));
    Console.WriteLine($"PASS {proof}: {entry}");
}

var runtime = System.Reflection.Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.Strings")!;
CheckRuntime("Empty", "Strings::Empty()", [[]]);
CheckRuntime("Stars", "Strings::Stars(System.Int32)", [[-1], [0], [3]]);
CheckRuntime("Repeat", "Strings::Repeat(System.Int32,System.Char)",
    [[-1, 'x'], [0, 'x'], [2, '\u6f22'], [1, '\0'], [2, '\ud800']]);

void CheckRuntime(string name, string entry, object[][] cases)
{
    var method = runtime.GetMethod(name)!;
    var output = Path.Combine(root, "Runtime" + name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "Proof.lean");
    var claims = cases.Select(arguments =>
    {
        var inputs = arguments.Select(argument =>
            FormattableString.Invariant($".scalar (.i32 ({Convert.ToInt32(argument)}))"));
        return $"    observe [{string.Join(", ", inputs)}] =\n      {HostResult(method, arguments)}";
    });
    File.WriteAllText(proof, $$"""
        import Extracted
        import CIL.Safety.LiteralImage
        import CIL.Safety.Execution

        /-! Compare the extracted entry with the same calls on .NET. -/
        open CIL.Safety
        namespace ExampleProof

        /-- A string result distinguishes the interned empty object from newly allocated bytes. -/
        inductive Observation where
          | empty | created (bytes : List (BitVec 8)) | outOfRange | unexpected

        /-- Read the full initialized allocation of each fresh string returned by the entry. -/
        def observe (args : List Value) : Observation := Id.run do
          let .ok (empty, initial) := LiteralImage.intern Memory.empty "" | return .unexpected
          match invoke Extracted.program 64 0 args initial with
          | .error ⟨_, _, .thrown .argumentOutOfRange⟩ => return .outOfRange
          | .ok (memory, [.object (.address text)]) =>
            if text == empty then return .empty
            let some object := memory.allocations text.allocation | return .unexpected
            if text.offset != 0 || !object.live || object.kind != .object stringType then
              return .unexpected
            let cells := (List.range object.layout.size).map (memory.cells text.allocation)
            if !cells.all (·.initialized) then return .unexpected
            return .created (cells.map (·.bits))
          | _ => return .unexpected

        /-- The entry returns the host's string or throws its exception. -/
        theorem correctness :
        {{string.Join(" ∧\n", claims)}} := by and_intros <;> cil_kernel_rfl
        #print axioms correctness
        end ExampleProof
        """);
    verification.Verify(assembly, "Examples", entry, proof, output);
    Console.WriteLine($"PASS checked string model against .NET: {entry}");
}

static string HostResult(System.Reflection.MethodInfo method, object[] arguments)
{
    string text;
    try
    {
        text = (string)method.Invoke(null, arguments)!;
    }
    catch (System.Reflection.TargetInvocationException exception)
        when (exception.InnerException?.GetType() == typeof(ArgumentOutOfRangeException))
    {
        return ".outOfRange";
    }
    if (ReferenceEquals(text, string.Empty))
        return ".empty";

    // Serialize the host's raw code units in the model's layout. Encoding would replace lone surrogates.
    const int header = sizeof(int), terminator = sizeof(char), padding = 4;
    var bytes = new byte[header + text.Length * sizeof(char) + terminator + padding];
    BinaryPrimitives.WriteInt32LittleEndian(bytes, text.Length);
    for (var index = 0; index < text.Length; index++)
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(header + index * sizeof(char)), text[index]);
    return $".created [{string.Join(", ", bytes)}]";
}

// String.Empty is the interned literal and new string(char, int) runs its model only as System.Runtime's members.
// A forged assembly scope or a same-named type of another module is rejected by name.
foreach (var mutation in new[] { "emptyScope", "emptyType", "fillScope" })
{
    var output = Path.Combine(root, "Lookalike-" + mutation);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    var selector = mutation == "fillScope" ? "Strings::Stars(System.Int32)" : "Strings::Empty()";
    var expected = mutation == "fillScope" ? "System.String::.ctor(System.Char,System.Int32)" :
        "Only System.Runtime's static readonly String.Empty is the interned empty literal";
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var strings = module.GetType("Examples.Strings");
        var forgedScope = new AssemblyNameReference("Forged", new Version(11, 0));
        module.AssemblyReferences.Add(forgedScope);
        var empty = strings.Methods.Single(method => method.Name == "Empty").Body.Instructions
            .Single(site => site.OpCode.Code == Code.Ldsfld);
        var fill = strings.Methods.Single(method => method.Name == "Stars").Body.Instructions
            .Single(site => site.OpCode.Code == Code.Newobj);
        switch (mutation)
        {
            case "emptyScope":
                ((FieldReference)empty.Operand).DeclaringType.Scope = forgedScope;
                break;
            case "emptyType":
                const Mono.Cecil.TypeAttributes sealedClass = Mono.Cecil.TypeAttributes.Public |
                    Mono.Cecil.TypeAttributes.Sealed;
                const Mono.Cecil.FieldAttributes readonlyStatic = Mono.Cecil.FieldAttributes.Public |
                    Mono.Cecil.FieldAttributes.Static | Mono.Cecil.FieldAttributes.InitOnly;
                var forged = new TypeDefinition("System", "String", sealedClass, module.TypeSystem.Object);
                var forgedField = new FieldDefinition("Empty", readonlyStatic, module.TypeSystem.String);
                forged.Fields.Add(forgedField);
                module.Types.Add(forged);
                empty.Operand = forgedField;
                break;
            case "fillScope":
                ((MethodReference)fill.Operand).DeclaringType.Scope = forgedScope;
                break;
            default: throw new InvalidOperationException("Unknown string lookalike fixture: " + mutation);
        }
        module.Write(dll);
    }
    var result = Execute(["dotnet", ExtractorPath, "extract", dll, selector, output]);
    if (result.Code != 1 || File.Exists(Path.Combine(output, "Extracted.lean")) ||
        !result.Output.Replace("\r\n", "\n").Contains(expected, StringComparison.Ordinal))
    {
        throw new InvalidOperationException($"String lookalike accepted or misreported: {mutation}\n{result.Output}");
    }
    Console.WriteLine($"PASS string lookalike rejected: {mutation}");
}

// String.Create folds the compiler's cached delegate only when no other code changes the cache or its singleton.
// The lambda must also never read its receiver, which the model passes as null.
const string genericEntry = "GenericStrings`1::Repeat(System.Int32,System.Char)";
var closed = Path.Combine(root, "GenericCache");
Run(["dotnet", ExtractorPath, "extract", assembly, genericEntry, closed, "--type-argument", "System.Byte"]);
var sessionPath = verification.SessionLeanPath(verification.Library(CommonInputs()));
var diagnostics = Run([verification.LeanExecutable, Path.Combine(closed, "Extracted.lean")], leanPath: sessionPath);
if (diagnostics.Contains("sorryAx", StringComparison.Ordinal))
{
    throw new InvalidOperationException(diagnostics);
}
Console.WriteLine("PASS generic delegate cache");

// The store names the right FieldDef but writes a different instantiation's cache.
var mixed = Path.Combine(root, "MixedCache");
Directory.CreateDirectory(mixed);
var mixedDll = Path.Combine(mixed, "Examples.dll");
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var method = module.GetType("Examples.GenericStrings`1").Methods.Single(method => method.Name == "Repeat");
    var store = method.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Stsfld);
    var cache = (FieldReference)store.Operand;
    var owner = new GenericInstanceType(((GenericInstanceType)cache.DeclaringType).ElementType)
    {
        GenericArguments = { module.TypeSystem.Int32 }
    };
    store.Operand = new FieldReference(cache.Name, cache.FieldType, owner);
    module.Write(mixedDll);
}
var rejected = Execute(["dotnet", ExtractorPath, "extract", mixedDll, genericEntry, mixed,
    "--type-argument", "System.Byte"]);
if (rejected.Code != 1 || File.Exists(Path.Combine(mixed, "Extracted.lean")) ||
    !rejected.Output.Contains("Unsupported static field load: System.Buffers.SpanAction", StringComparison.Ordinal))
{
    throw new InvalidOperationException($"Mixed delegate cache accepted or misreported\n{rejected.Output}");
}
Console.WriteLine("PASS mixed delegate cache rejected");

const string repeatSelector = "Strings::Repeat(System.Int32,System.Char)";

// The search for other cache accesses covers the whole module, but it resolves only fields that can be a cache.
// Vendor may forward a name it shares with the cache's class to this module, so that reference is refused.
foreach (var (unpinned, refusal) in new[]
{
    ("UnpinnedField", null),
    ("UnpinnedNamesake", null),
    ("UnpinnedCache", "Unpinned assembly reference: Vendor"),
})
{
    var output = Path.Combine(root, unpinned);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var vendor = new AssemblyNameReference("Vendor", new Version(1, 0, 0, 0));
        module.AssemblyReferences.Add(vendor);
        var strings = module.GetType("Examples.Strings");
        var read = new MethodDefinition("ReadVendor", Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
        var il = read.Body.GetILProcessor();
        switch (unpinned)
        {
            case "UnpinnedField":
                var box = new TypeReference("Vendor", "Box", module, vendor);
                read.Parameters.Add(new ParameterDefinition(box));
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldfld, new FieldReference("Value", module.TypeSystem.Int32, box));
                break;
            case "UnpinnedNamesake":
                var inner = new TypeDefinition("", "Inner", Mono.Cecil.TypeAttributes.NestedPrivate,
                    module.TypeSystem.Object);
                inner.Fields.Add(new FieldDefinition("Value", Mono.Cecil.FieldAttributes.Public |
                    Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Int32));
                strings.NestedTypes.Add(inner);
                il.Emit(OpCodes.Ldsfld, new FieldReference("Value", module.TypeSystem.Int32, VendorNested("Inner")));
                break;
            case "UnpinnedCache":
                var lambdas = VendorNested("<>c");
                il.Emit(OpCodes.Ldsfld, new FieldReference("<>9", lambdas, lambdas));
                break;
            default: throw new InvalidOperationException("Unknown unpinned field fixture: " + unpinned);
        }
        il.Emit(OpCodes.Pop);
        il.Emit(OpCodes.Ret);
        strings.Methods.Add(read);
        module.Write(dll);

        TypeReference VendorNested(string name) => new("", name, module, vendor)
        {
            DeclaringType = new TypeReference("Examples", "Strings", module, vendor)
        };
    }
    var result = Execute(["dotnet", ExtractorPath, "extract", dll, repeatSelector, output]);
    var extracted = File.Exists(Path.Combine(output, "Extracted.lean"));
    if (refusal is null ? result.Code != 0 || !extracted
        : result.Code != 1 || extracted || !result.Output.Contains(refusal, StringComparison.Ordinal))
    {
        throw new InvalidOperationException($"Unexpected delegate cache result beside {unpinned}\n{result.Output}");
    }
    Console.WriteLine($"PASS delegate cache {(refusal is null ? "beside" : "refused beside")} {unpinned}");
}

foreach (var (mutation, expected) in new[]
{
    ("cacheCleared", "every access to the cache is such a window with the same target"),
    ("publicOwner", "a private compiler-generated class owns the cache"),
    ("threadReceiver", "both fields are shared"),
    ("singletonStored", "no code but its static constructor writes or addresses the receiver"),
    ("cacheNamesake", "the cache and the receiver each have a unique field name on their owner"),
    ("singletonNamesake", "the cache and the receiver each have a unique field name on their owner"),
    ("receiverRead", "the target is a non-virtual instance method that never reads its receiver"),
})
{
    var output = Path.Combine(root, "DelegateCache-" + mutation);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var strings = module.GetType("Examples.Strings");
        var lambdas = strings.NestedTypes.Single(type => type.Name == "<>c");
        var cache = lambdas.Fields.Single(field => field.Name.StartsWith("<>9__", StringComparison.Ordinal));
        var singleton = lambdas.Fields.Single(field => field.Name == "<>9");
        var stars = strings.Methods.Single(method => method.Name == "Stars").Body.GetILProcessor();
        var first = stars.Body.Instructions[0];
        switch (mutation)
        {
            case "publicOwner":
                lambdas.IsNestedPublic = true;
                break;
            case "threadReceiver":
                var threadStatic = new TypeReference("System", "ThreadStaticAttribute",
                    module, module.TypeSystem.CoreLibrary);
                var constructor = new MethodReference(".ctor", module.TypeSystem.Void, threadStatic) { HasThis = true };
                singleton.CustomAttributes.Add(new CustomAttribute(constructor));
                break;
            case "cacheCleared":
                stars.InsertBefore(first, stars.Create(OpCodes.Ldnull));
                stars.InsertBefore(first, stars.Create(OpCodes.Stsfld, cache));
                break;
            case "singletonStored":
                stars.InsertBefore(first, stars.Create(OpCodes.Ldnull));
                stars.InsertBefore(first, stars.Create(OpCodes.Stsfld, singleton));
                break;
            case "cacheNamesake":
                var action = (GenericInstanceType)cache.FieldType;
                var vendorAction = new TypeReference(action.Namespace, action.Name, module, Vendor());
                foreach (var _ in action.GenericArguments)
                {
                    vendorAction.GenericParameters.Add(new GenericParameter(vendorAction));
                }
                var vendorInstance = new GenericInstanceType(vendorAction);
                foreach (var argument in action.GenericArguments)
                {
                    vendorInstance.GenericArguments.Add(argument);
                }
                ClearBehindNamesake(cache, vendorInstance);
                break;
            case "singletonNamesake":
                ClearBehindNamesake(singleton, new TypeReference("", lambdas.Name, module, Vendor())
                {
                    DeclaringType = new TypeReference(strings.Namespace, strings.Name, module, Vendor())
                });
                break;
            case "receiverRead":
                var lambda = lambdas.Methods
                    .Single(method => method.Name.StartsWith("<Repeat>", StringComparison.Ordinal))
                    .Body.GetILProcessor();
                var entry = lambda.Body.Instructions[0];
                lambda.InsertBefore(entry, lambda.Create(OpCodes.Ldarg_0));
                lambda.InsertBefore(entry, lambda.Create(OpCodes.Pop));
                break;
            default: throw new InvalidOperationException("Unknown delegate cache fixture: " + mutation);
        }
        module.Write(dll);

        AssemblyNameReference Vendor()
        {
            var vendor = module.AssemblyReferences.SingleOrDefault(reference => reference.Name == "Vendor");
            if (vendor is null)
            {
                module.AssemblyReferences.Add(vendor = new AssemblyNameReference("Vendor", new Version(1, 0, 0, 0)));
            }
            return vendor;
        }

        // The CLR stores to `field` through this reference, but Cecil resolves it to the namesake, which comes first.
        void ClearBehindNamesake(FieldDefinition field, TypeReference namesakeType)
        {
            lambdas.Fields.Insert(0, new FieldDefinition(field.Name, field.Attributes, namesakeType));
            stars.InsertBefore(first, stars.Create(OpCodes.Ldnull));
            stars.InsertBefore(first, stars.Create(OpCodes.Stsfld,
                new FieldReference(field.Name, field.FieldType, lambdas)));
        }
    }
    var result = Execute(["dotnet", ExtractorPath, "extract", dll, repeatSelector, output]);
    if (result.Code != 1 || File.Exists(Path.Combine(output, "Extracted.lean")) ||
        !result.Output.Replace("\r\n", "\n").Contains(expected, StringComparison.Ordinal))
    {
        throw new InvalidOperationException(
            $"Delegate cache mutation accepted or misreported: {mutation}\n{result.Output}");
    }
    Console.WriteLine($"PASS delegate cache mutation rejected: {mutation}");
}

// The compiled #US entry contains controls and both ends of the supplementary scalar range.
const string scalarText = "A\0\b\f\uFFFF\U00010000\U0010FFFFZ";
var unicode = Path.Combine(root, "Unicode");
Directory.CreateDirectory(unicode);
var changedAssembly = Path.Combine(unicode, "Examples.dll");
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var load = module.GetType("Examples.Strings").Methods.Single(method => method.Name == "OrNone")
        .Body.Instructions.Single(site => site.OpCode.Code == Code.Ldstr);
    load.Operand = scalarText;
    module.Write(changedAssembly);
}
var wrongDirectory = Path.Combine(unicode, "Modified");
Directory.CreateDirectory(wrongDirectory);
var wrongAssembly = Path.Combine(wrongDirectory, "Examples.dll");
var image = File.ReadAllBytes(changedAssembly);
var payload = System.Text.Encoding.Unicode.GetBytes(scalarText);
var offset = image.AsSpan().IndexOf(payload);
if (offset < 0 || image.AsSpan().LastIndexOf(payload) != offset)
    throw new InvalidDataException("Expected a unique physical Unicode fixture literal");
// Change only the low surrogate of U+10000, giving U+10001 in the same #US entry.
var lowSurrogate = offset + (scalarText.IndexOf("\U00010000", StringComparison.Ordinal) + 1) * sizeof(char);
image[lowSurrogate]++;
File.WriteAllBytes(wrongAssembly, image);

foreach (var (dll, expected) in new[] { (changedAssembly, scalarText),
    (wrongAssembly, scalarText.Replace("\U00010000", "\U00010001", StringComparison.Ordinal)) })
{
    var strings = System.Reflection.Assembly.Load(File.ReadAllBytes(dll)).GetType("Examples.Strings")!;
    if (!Equals(strings.GetMethod("OrNone")!.Invoke(null, [null]), expected))
        throw new InvalidOperationException("The CLR did not load the expected UTF-16 literal");
}
const string loadSelector = "Strings::OrNone(System.String)";
verification.VerifyContractVariant(changedAssembly, "Examples", loadSelector, Path.Combine(unicode, "Original"),
    wrongAssembly, loadSelector, Path.Combine(unicode, "Changed"), """
    private def text (point : Nat) :=
      String.ofList ([65, 0, 8, 12, 65535, point, 1114111, 90].map Char.ofNat)

    /-- Passing null returns the original literal's interned object and preserves caller memory. -/
    def originalLiteral : MethodContract Reference Reference where
      args _ := [.object .null]
      results found := [.object (.address found)]
      pre expected memory := memory.literals.lookup (text 65536) = some expected ∧
        formObject memory (.address expected) = .ok (.object (.address expected))
      footprint _ := []
      post expected before after found := after = before.enterActivation ∧ found = expected
    """, """
    theorem correctness : originalLiteral.Holds Extracted.program 0 := by
      intro expected memory ready
      obtain ⟨bound, formed⟩ := ready
      apply MethodContract.Holds.intro (c := originalLiteral) (input := expected) memory.enterActivation expected ?_
        (Confined.enterActivation _ _) ⟨rfl, rfl⟩
      change ∃ fuel, invoke Extracted.program fuel 0 [.object .null] memory =
        .ok (memory.enterActivation, [.object (.address expected)])
      cil_checked_steps [formed]
      have atSite : Extracted.method0.code[4]? = some (.ldstr (text 65536)) := by decide +kernel
      apply Eq.trans (run_next (body := Extracted.method0) rfl atSite (by
        rw [step_ldstr_eq, literalObject_of_lookup (memory := memory.enterActivation) bound,
          formObject_enterActivation, formed]
        rfl))
      cil_checked_steps [formed]
    """, """
    private def strings : Memory := { Memory.empty with
      allocations := fun id => if id < 2 then some {
        kind := .object ⟨.object CIL.Extraction.coreLibraryScope "System.String", []⟩
        layout := ⟨16, 8, []⟩ } else none
      nextIdentity := 2
      literals := [(text 65536, ⟨0, 0⟩), (text 65537, ⟨1, 0⟩)] }

    theorem correctness : originalLiteral.Refuted Extracted.program 0 := by
      apply MethodContract.Refuted.of_return (c := originalLiteral) (input := ⟨0, 0⟩)
        (initial := strings) (fuel := 8) (values := [.object (.address ⟨1, 0⟩)])
        (And.intro rfl rfl) rfl
      rintro ⟨_, found, encoded, _, rfl⟩
      revert encoded
      decide +kernel
    """, imports: "import CIL.Safety.SymbolicExecution");
Console.WriteLine("PASS exact UTF-16 literal binding and verified one-byte surrogate-pair counterexample");

foreach (var mutation in new[] { "read", "highSurrogate", "lowSurrogate", "argumentAddress", "localAddress", "byref", "modified" })
{
    var output = Path.Combine(root, "Reject-" + mutation);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    string expected, selector = "Strings::Pick(System.Boolean,System.String,System.String)";
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var method = module.GetType("Examples.Strings").Methods.Single(candidate => candidate.Name == "Pick");
        var il = method.Body.GetILProcessor();
        var start = method.Body.Instructions[0];
        var text = module.TypeSystem.String;
        switch (mutation)
        {
            case "read":
                var empty = new MethodReference("IsNullOrEmpty", module.TypeSystem.Boolean, text);
                empty.Parameters.Add(new ParameterDefinition(text));
                il.InsertBefore(start, il.Create(OpCodes.Ldarg_1));
                il.InsertBefore(start, il.Create(OpCodes.Call, empty));
                il.InsertBefore(start, il.Create(OpCodes.Pop));
                expected = "Rejected external call: System.Boolean System.String::IsNullOrEmpty(System.String)";
                break;
            case "highSurrogate" or "lowSurrogate":
                il.InsertBefore(start, il.Create(OpCodes.Ldstr, mutation == "highSurrogate" ? "\uD800" : "\uDC00"));
                il.InsertBefore(start, il.Create(OpCodes.Pop));
                expected = "Unsupported string literal: an unpaired UTF-16 surrogate";
                break;
            case "argumentAddress":
                il.InsertBefore(start, il.Create(OpCodes.Ldarga_S, method.Parameters[1]));
                il.InsertBefore(start, il.Create(OpCodes.Pop));
                expected = "Unsupported address of a class instance argument: " + method.FullName;
                break;
            case "localAddress":
                il.InsertBefore(start, il.Create(OpCodes.Ldloca_S, method.Body.Variables[0]));
                il.InsertBefore(start, il.Create(OpCodes.Pop));
                expected = "Unsupported address of a class instance local: " + method.FullName;
                break;
            case "byref":
                method.Parameters[1].ParameterType = new ByReferenceType(text);
                selector = "Strings::Pick(System.Boolean,System.String&,System.String)";
                expected = "Unsupported by-reference class instance: System.String&";
                break;
            case "modified":
                method.Parameters[1].ParameterType = new OptionalModifierType(module.TypeSystem.Object, text);
                selector = "Strings::Pick(System.Boolean,System.String modopt(System.Object),System.String)";
                expected = "Custom modifiers are unsupported in method signatures";
                break;
            default: throw new InvalidOperationException("Unknown string rejection fixture: " + mutation);
        }
        module.Write(dll);
    }
    var result = Execute(["dotnet", ExtractorPath, "extract", dll, selector, output]);
    if (result.Code != 1 || File.Exists(Path.Combine(output, "Extracted.lean")) ||
        !result.Output.Replace("\r\n", "\n").Contains(expected, StringComparison.Ordinal))
        throw new InvalidOperationException($"Incorrect string rejection: {mutation}\n{result.Output}");
    Console.WriteLine($"PASS string rejection: {mutation}");
}
Console.WriteLine("PASS strings: passed, returned, stored and loaded as literals; reads and addresses rejected by name");
