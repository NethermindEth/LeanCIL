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

using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/NullReferences");
Directory.CreateDirectory(root);
var runtime = Assembly.Load(File.ReadAllBytes(assembly));
var owner = runtime.GetType("Examples.NullReferences")!;
var limbs = runtime.GetType("Examples.FourLimbs")!;
using var source = ModuleDefinition.ReadModule(assembly);
var methods = source.GetType("Examples.NullReferences").Methods;
Run(["lake", "build", "Tests.UnsafeCallEvidence"], verification.CheckoutPackage());

// Every byte of the caller's 32-byte struct is 0x25, so each limb is 0x2525252525252525.
const string memory = """
def memory : CIL.Safety.Memory := { Tests.caller with
  allocations := fun id => if id = 0 then some ⟨.callerStack, ⟨32, 1, []⟩, true, [32]⟩ else none
  cells := fun _ _ => ⟨37, true⟩
  views := [⟨0, 0, 32, true, true⟩] }
""";
object caller = Activator.CreateInstance(limbs)!;
limbs.GetField("A")!.SetValue(caller, 0x2525252525252525UL);

// .NET decides each outcome; a NullReferenceException must be the modelled null-dereference fault at `fault`.
string Claim(string name, object[] input, string args, string state, string fault)
{
    string outcome;
    try
    {
        outcome = owner.GetMethod(name)!.Invoke(null, input) switch
        {
            null => ".ok []",
            bool value => $".ok [.scalar (.i32 {(value ? 1 : 0)})]",
            ulong value => $".ok [.scalar (.i64 {value})]",
            var value => throw new InvalidOperationException($"Unexpected result {value} from {name}")
        };
    }
    catch (TargetInvocationException error) when (error.InnerException is NullReferenceException)
    {
        if (fault.Length == 0) throw new InvalidOperationException($"{name} unexpectedly dereferenced null");
        outcome = $".error ⟨0, {fault}⟩";
    }
    return $"(CIL.Safety.invoke Extracted.program 16 0 [{args}] {state}).map Prod.snd = {outcome}";
}

var cases = new (string Name, string[] Claims)[]
{
    ("IsNull", [Claim("IsNull", [], "", "CIL.Safety.Memory.empty", "")]),
    ("IsLive", [Claim("IsLive", [0UL], "Tests.reference", "Tests.caller", "")]),
    ("Read", [Claim("Read", [], "", "CIL.Safety.Memory.empty", "1, .memory .nullDereference .null 8")]),
    ("Write", [Claim("Write", [7UL], ".scalar (.i64 7)", "CIL.Safety.Memory.empty", "2, .memory .nullDereference .null 0")]),
    ("ReadField", [Claim("ReadField", [], "", "CIL.Safety.Memory.empty", "1, .memory .nullDereference .null 0")]),
    ("WriteField", [Claim("WriteField", [7UL], ".scalar (.i64 7)", "CIL.Safety.Memory.empty", "2, .memory .nullDereference .null 0")]),
    ("Optional", [
        Claim("Optional", [caller, false], "Tests.reference, .scalar (.i32 0)", "memory", ""),
        Claim("Optional", [caller, true], "Tests.reference, .scalar (.i32 1)", "memory", "")]),
    ("Unchecked", [
        Claim("Unchecked", [caller, false], "Tests.reference, .scalar (.i32 0)", "memory", "7, .memory .nullDereference .null 0"),
        Claim("Unchecked", [caller, true], "Tests.reference, .scalar (.i32 1)", "memory", "")])
};
var requests = cases.Select(item =>
{
    var output = Path.Combine(root, item.Name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "BoundaryProof.lean");
    File.WriteAllText(proof, "import Extracted\nimport Tests.Support\nnamespace ExampleProof\n" + memory +
        "\ntheorem correctness :\n" + string.Join(" ∧\n", item.Claims) + " := by\n  exact " +
        (item.Claims.Length == 1 ? "rfl" : "⟨" + string.Join(", ", item.Claims.Select(_ => "rfl")) + "⟩") + "\nend ExampleProof\n");
    if (item.Name is "IsNull" or "IsLive")
    {
        var (pc, operation, forgery) = item.Name == "IsNull"
            ? (0, ".nullRef", ".ldc_i8 0")
            : (1, ".isNullRef", ".ldnull");
        File.AppendAllText(proof, $$"""

            namespace ExampleProof
            open CIL CIL.Extraction
            /-- The compiled null helper keeps its operand and rejects the forged stack operation. -/
            theorem nullHelperCall :
                let raw := Extracted.method0Closed.code[{{pc}}]'(by decide +kernel)
                let kept := Extracted.method0.code[{{pc}}]'(by decide +kernel)
                let check := fun emitted => runtimeCatalog.siteAgrees Extracted.environment
                  Extracted.profile raw emitted none true
                And ((match kept with
                 | .call method _ => runtimeModel Extracted.environment .call method
                 | _ => none) = some (.memory {{operation}}))
                  (check kept && !check ({{forgery}}) && (match kept with
                   | .call method _ => !check (.call method { tail := true })
                   | _ => false)) := by
              decide +kernel
            #print axioms nullHelperCall
            end ExampleProof

            """);
    }
    return new GeneratedVerification(methods.Single(m => m.Name == item.Name).FullName, proof, output);
}).ToArray();
verification.VerifyGeneratedBatch(assembly, "Examples", requests);
foreach (var item in cases) Console.WriteLine($"PASS {item.Name}: {item.Claims.Length} runtime comparisons");

foreach (var (name, selector) in new[] { ("Read", "NullReferences::Read()"), ("IsLive", "NullReferences::IsLive(ulong&)") })
foreach (var mutation in new[] { "class", "float", "void", "byref", "pointer", "arity", "parameter", "return", "instance", "scope", "version" })
{
    var output = Path.Combine(root, $"Reject-{name}-{mutation}");
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    string expectedDiagnostic;
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var method = module.GetType("Examples.NullReferences").Methods.Single(m => m.Name == name);
        var call = (GenericInstanceMethod)method.Body.Instructions.Single(i => i.Operand is MethodReference).Operand;
        switch (mutation)
        {
            case "class": call.GenericArguments[0] = module.TypeSystem.String; break;
            case "float": call.GenericArguments[0] = module.TypeSystem.Single; break;
            case "void": call.GenericArguments[0] = module.TypeSystem.Void; break;
            case "byref": call.GenericArguments[0] = new ByReferenceType(module.TypeSystem.Int32); break;
            case "pointer": call.GenericArguments[0] = new PointerType(module.TypeSystem.Int32); break;
            case "arity": call.GenericArguments.Add(module.TypeSystem.Int32); break;
            case "parameter":
                if (call.Parameters.Count == 0) call.Parameters.Add(new ParameterDefinition(module.TypeSystem.Int32));
                else call.Parameters[0].ParameterType = module.TypeSystem.Int32;
                break;
            case "return": call.ReturnType = module.TypeSystem.Int32; break;
            case "instance": call.ElementMethod.HasThis = true; break;
            case "scope": call.DeclaringType.Scope = module; break;
            case "version": ((AssemblyNameReference)call.DeclaringType.Scope).Version = new Version(12, 0, 0, 0); break;
        }
        expectedDiagnostic = mutation switch
        {
            "class" => "Unsupported type: System.String",
            "float" => "Unsupported type: System.Single",
            "void" => "Unsupported type: System.Void",
            "byref" => "Unsupported Unsafe element type: System.Int32&",
            "pointer" => "Unsupported Unsafe element type: System.Int32*",
            "parameter" when name == "Read" => "Invalid evaluation stack during reachability",
            "arity" or "parameter" or "return" => "External managed dependency: " + call.FullName,
            "instance" => "Invalid evaluation stack during reachability",
            "scope" => "Unsupported generic call: " + call.FullName,
            "version" => "Unsupported type identity: System." + (name == "Read" ? "UInt64" : "Boolean") +
                " [System.Runtime, Version=12.0.0.0, Culture=neutral, PublicKeyToken=b03f5f7f11d50a3a]",
            _ => throw new InvalidOperationException("Unknown null-reference rejection fixture: " + mutation)
        };
        module.Write(dll);
    }
    File.Delete(Path.Combine(output, "Extracted.lean"));
    var result = Execute(Extract("extract", dll, "Examples", selector, output));
    if (result.Code != 1 || File.Exists(Path.Combine(output, "Extracted.lean")) || File.Exists(Path.Combine(output, "verified.json")) ||
        !result.Output.Contains(expectedDiagnostic, StringComparison.Ordinal))
        throw new InvalidOperationException($"Incorrect {name} rejection: {mutation}\n{result.Output}");
    Console.WriteLine($"PASS {name} rejection: {mutation}");
}
Console.WriteLine("PASS null references: detection, faulting accesses, optional references, forged bindings and metadata rejection");
