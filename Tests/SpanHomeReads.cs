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
#:include GeneratedEvidence.cs

using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;

// SavedLength stores its first span in a local, takes the local's address, stores the second span there and reads
// the length through the address. The CLR reads the slot when the getter runs, so the result is the second length.
var root = At("artifacts/SpanHomeReads");
Directory.CreateDirectory(root);
var evidence = new GeneratedEvidence(root);
var assembly = Path.Combine(root, "Examples.dll");
using (var module = ModuleDefinition.ReadModule(At("Examples/Assembly/bin/Examples.dll")))
{
    var type = module.GetType("Examples.MemorySpans");
    var byRef = type.Methods.Single(method => method.Name == "ByRefSpan");
    var call = byRef.Body.Instructions.Single(instruction => instruction.OpCode == OpCodes.Call);
    var getter = (MethodReference)call.Operand;
    var span = ((ByReferenceType)byRef.Parameters[0].ParameterType).ElementType;
    var savedLength = new MethodDefinition("SavedLength",
        Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int32);
    savedLength.Parameters.Add(new ParameterDefinition(span));
    savedLength.Parameters.Add(new ParameterDefinition(span));
    var local = new VariableDefinition(span);
    savedLength.Body.Variables.Add(local);
    savedLength.Body.InitLocals = true;
    var il = savedLength.Body.GetILProcessor();
    il.Emit(OpCodes.Ldarg_0);
    il.Emit(OpCodes.Stloc_0);
    il.Emit(OpCodes.Ldloca_S, local);
    il.Emit(OpCodes.Ldarg_1);
    il.Emit(OpCodes.Stloc_0);
    il.Emit(OpCodes.Call, getter);
    il.Emit(OpCodes.Ret);
    type.Methods.Add(savedLength);

    // RetypedSlice passes a ReadOnlySpan<int> local's address to ReadOnlySpan<byte>.Slice(1), as hand-written IL
    // may. The CLR reads the local as a byte span and slices one byte; Lean faults at the call.
    var byteSlice = CalledMethod(module.GetType("Examples.SpanReferences"), "Temporary", "Slice");
    var getReference = CalledMethod(module.GetType("Examples.StaticSpans"), "First", "GetReference");
    var wordSpan = new GenericInstanceType(((GenericInstanceType)byteSlice.DeclaringType).ElementType);
    wordSpan.GenericArguments.Add(module.TypeSystem.Int32);
    var retypedSlice = new MethodDefinition("RetypedSlice",
        Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int32);
    retypedSlice.Parameters.Add(new ParameterDefinition(wordSpan));
    var words = new VariableDefinition(wordSpan);
    retypedSlice.Body.Variables.Add(words);
    retypedSlice.Body.InitLocals = true;
    il = retypedSlice.Body.GetILProcessor();
    il.Emit(OpCodes.Ldarg_0);
    il.Emit(OpCodes.Stloc_0);
    il.Emit(OpCodes.Ldloca_S, words);
    il.Emit(OpCodes.Ldc_I4_1);
    il.Emit(OpCodes.Call, byteSlice);
    il.Emit(OpCodes.Call, getReference);
    il.Emit(OpCodes.Ldind_U1);
    il.Emit(OpCodes.Ret);
    type.Methods.Add(retypedSlice);

    // HolderRetypedSlice stores the span in a ref struct's ReadOnlySpan<int> field and passes the struct's
    // address, which is the field's, to the same Slice.
    var view = module.GetType("Examples.Capabilities").NestedTypes
        .Single(nested => nested.Name == "ReferenceFreeView");
    var holderAttributes = (view.Attributes & ~Mono.Cecil.TypeAttributes.VisibilityMask) |
        Mono.Cecil.TypeAttributes.Public;
    var holder = new TypeDefinition("Examples", "WordHolder", holderAttributes, view.BaseType);
    foreach (var attribute in view.CustomAttributes) holder.CustomAttributes.Add(attribute);
    var holderWords = new FieldDefinition("Words", Mono.Cecil.FieldAttributes.Public, wordSpan);
    holder.Fields.Add(holderWords);
    module.Types.Add(holder);
    var holderSlice = new MethodDefinition("HolderRetypedSlice",
        Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int32);
    holderSlice.Parameters.Add(new ParameterDefinition(wordSpan));
    var home = new VariableDefinition(holder);
    holderSlice.Body.Variables.Add(home);
    holderSlice.Body.InitLocals = true;
    il = holderSlice.Body.GetILProcessor();
    il.Emit(OpCodes.Ldloca_S, home);
    il.Emit(OpCodes.Ldarg_0);
    il.Emit(OpCodes.Stfld, holderWords);
    il.Emit(OpCodes.Ldloca_S, home);
    il.Emit(OpCodes.Ldc_I4_1);
    il.Emit(OpCodes.Call, byteSlice);
    il.Emit(OpCodes.Call, getReference);
    il.Emit(OpCodes.Ldind_U1);
    il.Emit(OpCodes.Ret);
    type.Methods.Add(holderSlice);
    module.Write(assembly);
}
RequireLeanFixtures("CIL.Extraction.Translation");
var memorySpans = Assembly.LoadFile(assembly).GetType("Examples.MemorySpans")!;
var runtime = memorySpans.GetMethod("SavedLength")!.CreateDelegate<SavedLength>();
int[] storage = [0, 0];
(int First, int Second)[] cases = [(1, 2), (2, 1)];
foreach (var (first, second) in cases)
{
    var length = runtime(storage.AsSpan(0, first), storage.AsSpan(0, second));
    if (length != second) throw new Exception($"CLR SavedLength({first}, {second}) returned {length}");
}
var output = Path.Combine(root, "SavedLength");
Run(["dotnet", ExtractorPath, "extract", assembly,
    "MemorySpans::SavedLength(System.Span`1<System.Int32>,System.Span`1<System.Int32>)", output]);
var source = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
var proof = Path.Combine(root, "SavedLength.lean");
var theorems = string.Concat(cases.Select(lengths => $$"""

    theorem saved_view_length_{{lengths.First}}_{{lengths.Second}} :
        (match CIL.Safety.invoke Extracted.program 32 0
            [view {{lengths.First}}, view {{lengths.Second}}] inputMemory with
         | .ok outcome => outcome.2 == [.scalar (.i32 {{lengths.Second}})]
         | .error _ => false) = true := by decide +kernel
    #print axioms saved_view_length_{{lengths.First}}_{{lengths.Second}}
    """));
File.WriteAllText(proof, source + $$"""

    /-- One live 16-byte caller allocation; the length getter reads no element bytes. -/
    private def inputMemory : CIL.Safety.Memory := { CIL.Safety.Memory.empty with
      allocations := fun identity => if identity == 0 then
        some ⟨.callerStack, ⟨16, 1, []⟩, true, [16]⟩ else none
      nextIdentity := 1 }

    /-- A writable int32 view of `length` elements at the start of allocation 0. -/
    private def view (length : Nat) : CIL.Safety.Value := .bufferSpan ⟨.address ⟨0, 0⟩, length, 4, true⟩
    """ + theorems + "\n");
evidence.Add(proof, "PASS span local read through its address after a later store: SavedLength");

int[] wordValues = [0x04030201, 0x08070605];
(string Name, int CallPc, string Receiver)[] retyped =
    [("RetypedSlice", 4, "span local"), ("HolderRetypedSlice", 5, "ref struct's span field")];
foreach (var (name, callPc, receiver) in retyped)
{
    var retypedByte = memorySpans.GetMethod(name)!.CreateDelegate<RetypedSlice>()(wordValues);
    if (retypedByte != 2) throw new Exception($"CLR {name} read byte {retypedByte}, not the second byte 2");
    var retypedOutput = Path.Combine(root, name);
    Run(["dotnet", ExtractorPath, "extract", assembly, $"MemorySpans::{name}(System.ReadOnlySpan`1<System.Int32>)",
        retypedOutput]);
    var retypedProof = Path.Combine(root, name + ".lean");
    File.WriteAllText(retypedProof, File.ReadAllText(Path.Combine(retypedOutput, "Extracted.lean")) + $$"""

        /-- Caller storage holding bytes 1, 2, 3, ..., the int32 words 0x04030201 and 0x08070605. -/
        private def wordMemory : CIL.Safety.Memory := { CIL.Safety.Memory.empty with
          allocations := fun identity => if identity == 0 then
            some ⟨.callerStack, ⟨16, 1, []⟩, true, [16]⟩ else none
          cells := fun _ offset => ⟨BitVec.ofNat 8 (offset + 1), true⟩
          views := [⟨0, 0, 16, true, false⟩]
          nextIdentity := 1 }

        /-- `Slice` given a home holding an int32 span faults instead of advancing 4 bytes. -/
        theorem retyped_slice_faults :
            (CIL.Safety.invoke Extracted.program 32 0 [.bufferSpan ⟨.address ⟨0, 0⟩, 2, 4, false⟩]
              wordMemory).map Prod.snd = .error ⟨0, {{callPc}}, .invalidState⟩ := by decide +kernel
        #print axioms retyped_slice_faults

        """);
    evidence.Add(retypedProof, $"PASS a {receiver} of another element type faults as a Slice receiver: {name}");
}
evidence.Check(replay: false);

/// <summary>The method that `caller`'s body calls with the name `callee`.</summary>
static MethodReference CalledMethod(TypeDefinition owner, string caller, string callee) =>
    (MethodReference)owner.Methods.Single(method => method.Name == caller).Body.Instructions
        .Single(instruction => instruction.OpCode == OpCodes.Call &&
            ((MethodReference)instruction.Operand).Name == callee).Operand;

/// <summary>The rewritten SavedLength, called with spans the CLR cannot box for reflection.</summary>
delegate int SavedLength(Span<int> first, Span<int> second);

/// <summary>The added RetypedSlice and HolderRetypedSlice, which read the first byte of their slice.</summary>
delegate int RetypedSlice(ReadOnlySpan<int> values);
