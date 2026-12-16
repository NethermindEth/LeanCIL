#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include PinnedMetadata.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Reflection;
using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;

// Layout identities come from the same physical rows as the instructions that use them.
static void WriteLayoutFixture(string source, string destination)
{
    using var module = ModuleDefinition.ReadModule(source);
    var valueType = module.GetType("Examples.Packet").BaseType;
    var inner = new TypeDefinition("Fixture", "ZInner", Mono.Cecil.TypeAttributes.Public |
        Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout,
        valueType);
    inner.Fields.Add(new FieldDefinition("Value", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.UInt64));
    module.Types.Add(inner);
    var outer = new TypeDefinition("Fixture", "AOuter", Mono.Cecil.TypeAttributes.Public |
        Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout,
        valueType);
    outer.Fields.Add(new FieldDefinition("Inner", Mono.Cecil.FieldAttributes.Public, inner));
    module.Types.Add(outer);
    var intrinsicsScope = module.AssemblyReferences.Single(reference => reference.Name == "System.Runtime.Intrinsics");
    var vector = new GenericInstanceType(new TypeReference("System.Runtime.Intrinsics", "Vector256`1",
        module, intrinsicsScope, true));
    vector.GenericArguments.Add(module.TypeSystem.UInt64);
    var vectorOwner = new TypeDefinition("Fixture", "VectorOwner", outer.Attributes, valueType);
    module.Types.Add(vectorOwner);
    vectorOwner.Fields.Add(new FieldDefinition("Tag", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Byte));
    vectorOwner.Fields.Add(new FieldDefinition("Vector", Mono.Cecil.FieldAttributes.Public, vector));
    var chain = new List<TypeDefinition>();
    for (var depth = 0; depth < 129; depth++)
    {
        var nested = new TypeDefinition("Fixture", "Depth" + depth, outer.Attributes, valueType);
        nested.Fields.Add(new FieldDefinition("Child", Mono.Cecil.FieldAttributes.Public,
            depth == 0 ? module.TypeSystem.UInt64 : chain[^1]));
        module.Types.Add(nested);
        chain.Add(nested);
    }
    module.Write(destination);
}

var extractor = Assembly.LoadFrom(ExtractorPath);
var indexType = extractor.GetType("Nethermind.LeanCIL.InstructionIndex", true)!;
var position = indexType.GetMethod("Position", BindingFlags.Instance | BindingFlags.NonPublic)!;
var isTarget = indexType.GetMethod("IsTarget", BindingFlags.Instance | BindingFlags.NonPublic)!;
var validateEntry = extractor.GetType("Nethermind.LeanCIL.InstructionPrefixes", true)!
    .GetMethod("Validate", BindingFlags.Static | BindingFlags.NonPublic)!;
object Index(MethodDefinition method) => Activator.CreateInstance(indexType,
    BindingFlags.Instance | BindingFlags.NonPublic, null, [method], null)!;
var metadata = extractor.GetType("Nethermind.LeanCIL.MetadataValidation", true)!;
var models = extractor.GetType("Nethermind.LeanCIL.RuntimeModels", true)!;
const BindingFlags internalStatic = BindingFlags.Static | BindingFlags.NonPublic;
var isAggregate = metadata.GetMethod("IsAggregate", internalStatic)!;
var coreInteger = models.GetMethod("CoreIntegerDefinition", internalStatic)!;
var validateIdentity = models.GetMethod("ValidateTypeIdentity", internalStatic)!;
using (var core = new PinnedMetadata(extractor, typeof(int).Assembly.Location))
{
    Type[] integers = [typeof(bool), typeof(char), typeof(sbyte), typeof(byte), typeof(short), typeof(ushort),
        typeof(int), typeof(uint), typeof(long), typeof(ulong), typeof(nint), typeof(nuint)];
    foreach (var integer in integers)
    {
        var definition = core.Module.GetType(integer.FullName!);
        if (!(bool)coreInteger.Invoke(null, [definition])! || (bool)isAggregate.Invoke(null, [definition, core.Module])!)
            throw new InvalidOperationException("CoreLib integer classified as an aggregate: " + integer);
        validateIdentity.Invoke(null, [definition, core.Module, "scalar"]);
    }
    foreach (var other in new[] { typeof(float), typeof(double), typeof(decimal), typeof(DateTime), typeof(string) })
        if ((bool)coreInteger.Invoke(null, [core.Module.GetType(other.FullName!)])!)
            throw new InvalidOperationException("Unexpected CoreLib integer definition: " + other);
}
Console.WriteLine("PASS pinned CoreLib integer definitions retain their scalar storage");

var layoutFixture = At("artifacts/InstructionIndexes/Layouts.dll");
Directory.CreateDirectory(Path.GetDirectoryName(layoutFixture)!);
WriteLayoutFixture(At("Examples/Assembly/bin/Examples.dll"), layoutFixture);
using var pinned = new PinnedMetadata(extractor, layoutFixture);
var module = pinned.Module;
var method = new MethodDefinition("Body", Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
var first = Instruction.Create(OpCodes.Nop);
var prefix = Instruction.Create(OpCodes.Readonly);
var address = Instruction.Create(OpCodes.Ldelema, module.TypeSystem.Int32);
var branch = Instruction.Create(OpCodes.Br, prefix);
foreach (var instruction in new[] { first, branch, prefix, address, Instruction.Create(OpCodes.Ret) })
    method.Body.Instructions.Add(instruction);
var index = Index(method);
for (var offset = 0; offset < method.Body.Instructions.Count; offset++)
    if ((int)position.Invoke(index, [method.Body.Instructions[offset]])! != offset)
        throw new Exception("Instruction position used byte offsets instead of identity");
if ((int)position.Invoke(index, [Instruction.Create(OpCodes.Nop)])! != -1)
    throw new Exception("Foreign instruction was admitted");
validateEntry.Invoke(null, [method]);
foreach (var switched in new[] { false, true })
{
    branch.OpCode = switched ? OpCodes.Switch : OpCodes.Br;
    branch.Operand = switched ? new[] { address, address } : address;
    index = Index(method);
    if (!(bool)isTarget.Invoke(index, [address])!) throw new Exception("Missing prefix-bypass target");
    try
    {
        validateEntry.Invoke(null, [method]);
        throw new Exception("Accepted a branch bypassing readonly");
    }
    catch (TargetInvocationException error) when (error.InnerException is InvalidDataException rejected &&
        rejected.Message.Contains("Branch enters the instruction after a prefix", StringComparison.Ordinal)) { }
}
method.Body.Instructions.Insert(0, Instruction.Create(OpCodes.Nop));
if ((int)position.Invoke(Index(method), [first])! != 1)
    throw new Exception("Fresh traversal retained stale instruction positions");
Console.WriteLine("PASS instruction identity, missing targets, fresh indexes and readonly branch/switch rejection");

var owner = new TypeDefinition("", "Methods", Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
module.Types.Add(owner);
var caller = new MethodDefinition("Caller", Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
var callee = new MethodDefinition("Callee", Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
owner.Methods.Add(caller);
owner.Methods.Add(callee);
callee.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
var call = Instruction.Create(OpCodes.Call, callee);
caller.Body.Instructions.Add(call);
caller.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
var validate = extractor.GetType("Nethermind.LeanCIL.OutlineInstructions", true)!
    .GetMethod("Validate", BindingFlags.Static | BindingFlags.NonPublic)!;
var methods = new Dictionary<MethodDefinition, int> { [caller] = 0, [callee] = 1 };
var sitesType = extractor.GetType("Nethermind.LeanCIL.ResolvedCallSites", true)!;
var sites = Activator.CreateInstance(sitesType)!;
sitesType.GetMethod("Add", BindingFlags.Instance | BindingFlags.NonPublic)!.Invoke(sites, [call, callee]);
void Validate(Instruction instruction) => validate.Invoke(null,
    [instruction, caller, methods, Index(caller), sites, null, null, null, null, null]);
List<(int Pc, string Link)> Links(SortedSet<int> targets) =>
    (List<(int, string)>)sitesType.GetMethod("Links", BindingFlags.Instance | BindingFlags.NonPublic)!
        .Invoke(sites, [caller, caller.Body.Instructions.ToHashSet(), methods, null, null, targets])!;

// The proof outline and the template link use the same bound target at the call site.
object? BoundCall(Instruction site) => sitesType.GetMethod("OutlineTarget", BindingFlags.Instance |
    BindingFlags.NonPublic)!.Invoke(sites, [site, methods, null]);
Validate(call);
if (BoundCall(call) is not System.Runtime.CompilerServices.ITuple direct ||
    !Equals(direct[0], Named("CallKind", "Static")) || !Equals(direct[1], 1) || !Equals(direct[2], 0))
    throw new Exception("Incorrect direct call binding");
var linked = new SortedSet<int>();
if (!Links(linked).SequenceEqual([(0, ".direct 1")]) || !linked.SetEquals([1]))
    throw new Exception("Incorrect call link or target");
caller.Body.GetILProcessor().InsertBefore(call, Instruction.Create(OpCodes.Tail));
linked.Clear();
Validate(call);
if (BoundCall(call) is not System.Runtime.CompilerServices.ITuple tail ||
    !Equals(tail[0], Named("CallKind", "Tail")) || !Equals(tail[1], 1) ||
    !Links(linked).SequenceEqual([(1, ".direct 1")]) || !linked.SetEquals([1]))
    throw new Exception("The prefixed call lost its target or its link at the call instruction");
methods.Remove(callee);
try
{
    Validate(call);
    throw new Exception("Unresolved method was assigned a call index");
}
catch (TargetInvocationException error) when (error.InnerException is InvalidDataException rejected &&
    rejected.Message.Contains("Unsupported or unresolved call", StringComparison.Ordinal)) { }
methods.Add(callee, 1);
caller.Body.Instructions.Clear();
var destination = Instruction.Create(OpCodes.Ret);
var choose = Instruction.Create(OpCodes.Switch, [destination, destination]);
caller.Body.Instructions.Add(Instruction.Create(OpCodes.Ldc_I4_0));
caller.Body.Instructions.Add(choose);
caller.Body.Instructions.Add(destination);
Validate(choose);
linked.Clear();
if (Links(linked).Count != 0 || linked.Count != 0) throw new Exception("A branch carries a call link");
Console.WriteLine("PASS call indexes reject missing callees and a switch requires no outline descriptor or call link");
var inner = module.GetType("Fixture.ZInner");
var outer = module.GetType("Fixture.AOuter");
var contextType = extractor.GetType("Nethermind.LeanCIL.MetadataValidation+LayoutContext", true)!;
object Context(ModuleDefinition owner, string architecture) => Activator.CreateInstance(contextType,
    BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic, null, [owner, architecture], null)!;
var context = Context(module, "scalar");
var layoutType = extractor.GetType("Nethermind.LeanCIL.LayoutEvidence", true)!;
var layouts = Activator.CreateInstance(layoutType, BindingFlags.Instance | BindingFlags.NonPublic,
    null, [new TypeReference[] { outer, inner }, context], null)!;
var layoutIndex = layoutType.GetMethod("Index", BindingFlags.Instance | BindingFlags.NonPublic)!;
if ((int)layoutIndex.Invoke(layouts, [inner])! != 0 || (int)layoutIndex.Invoke(layouts, [outer])! != 1 ||
    (int)layoutIndex.Invoke(layouts, [module.TypeSystem.String])! != -1)
    throw new Exception("Layout index lost topological order or admitted an absent type");
var emitted = new System.Text.StringBuilder();
layoutType.GetMethod("EmitLayouts", BindingFlags.Instance | BindingFlags.NonPublic)!.Invoke(layouts, [emitted, null]);
if (!emitted.ToString().Contains(
    "computedLayouts : Array Extraction.ComputedLayout := #[⟨layout1, 8, []⟩, ⟨layout0, 8, []⟩]",
    StringComparison.Ordinal))
    throw new Exception("Raw layout order was confused with emitted layout order");
Console.WriteLine("PASS layout indexes distinguish emitted and topological order and reject missing types");

var metadataType = extractor.GetType("Nethermind.LeanCIL.MetadataValidation", true)!;
var aggregateLayout = metadataType.GetMethod("AggregateLayout", BindingFlags.Static | BindingFlags.NonPublic,
    null, [typeof(TypeReference), typeof(ModuleDefinition), typeof(string)], null)!;
object Layout(TypeReference type) => aggregateLayout.Invoke(null, [type, module, "scalar"])!;
void RejectLayout(TypeReference type, string diagnostic)
{
    try { Layout(type); }
    catch (TargetInvocationException error) when (error.InnerException is InvalidDataException invalid &&
        invalid.Message.StartsWith(diagnostic, StringComparison.Ordinal)) { return; }
    throw new Exception("Invalid aggregate metadata was accepted: " + diagnostic);
}
var duplicateField = new FieldDefinition("Value", Mono.Cecil.FieldAttributes.Public |
    Mono.Cecil.FieldAttributes.Static, module.TypeSystem.UInt64);
inner.Fields.Add(duplicateField);
RejectLayout(outer, "Invalid field layout: ");
inner.Fields.Remove(duplicateField);
Layout(outer);
inner.Fields.Add(new FieldDefinition("Second", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.UInt64));
var changedLayout = Layout(outer);
if ((int)changedLayout.GetType().GetProperty("Size")!.GetValue(changedLayout)! != 16)
    throw new Exception("Aggregate indexes were reused after metadata changed");
Console.WriteLine("PASS aggregate validation observes field changes between calls");

var contextLayout = contextType.GetMethod("AggregateLayout", BindingFlags.Instance | BindingFlags.NonPublic)!;
var contextFields = contextType.GetMethod("Fields", BindingFlags.Instance | BindingFlags.NonPublic)!;
var contextFieldIndex = contextType.GetMethod("FieldIndex", BindingFlags.Instance | BindingFlags.NonPublic)!;
var freshContext = Context(module, "scalar");
var firstLayout = contextLayout.Invoke(freshContext, [outer])!;
if (!ReferenceEquals(firstLayout, contextLayout.Invoke(freshContext, [outer])) ||
    (int)firstLayout.GetType().GetProperty("Size")!.GetValue(firstLayout)! != 16)
    throw new Exception("The fresh context did not reuse the current nested layout");
if (!ReferenceEquals(contextFields.Invoke(freshContext, [inner]), contextFields.Invoke(freshContext, [inner])) ||
    (int)contextFieldIndex.Invoke(freshContext, [inner, inner.Fields[1], false])! != 1 ||
    (int)contextFieldIndex.Invoke(freshContext, [inner, duplicateField, false])! != -1)
    throw new Exception("Field snapshots lost field identity or instance order");
var vectorOwner = module.GetType("Fixture.VectorOwner");
int ContextSize(object selected, TypeReference type)
{
    var result = contextLayout.Invoke(selected, [type])!;
    return (int)result.GetType().GetProperty("Size")!.GetValue(result)!;
}
if (ContextSize(Context(module, "x64"), vectorOwner) != 64 ||
    ContextSize(Context(module, "arm64"), vectorOwner) != 48)
    throw new Exception("Layout results leaked between architectures");
var chain = Enumerable.Range(0, 129).Select(depth => module.GetType("Fixture.Depth" + depth)).ToArray();
var deepContext = Context(module, "scalar");
ContextSize(deepContext, chain[64]);
try
{
    ContextSize(deepContext, chain[^1]);
    throw new Exception("A cached child bypassed the aggregate nesting limit");
}
catch (TargetInvocationException error) when (error.InnerException is InvalidDataException invalid &&
    invalid.Message.StartsWith("Recursive or excessively nested aggregate layout:", StringComparison.Ordinal)) { }
Console.WriteLine("PASS layout contexts preserve architecture and nesting-validation boundaries");

var kind = extractor.GetType("Nethermind.LeanCIL.LeanEmitter", true)!
    .GetMethod("Kind", BindingFlags.Static | BindingFlags.NonPublic)!;
try
{
    kind.Invoke(null, [vectorOwner, module, "x64", Context(module, "arm64")]);
    throw new Exception("A mismatched layout context was accepted by emission");
}
catch (TargetInvocationException error) when (error.InnerException is InvalidDataException invalid &&
    invalid.Message == "Layout context does not match module or architecture.") { }
Console.WriteLine("PASS context-taking emission rejects mismatched architecture");

var indexHomes = extractor.GetType("Nethermind.LeanCIL.ParameterStorage", true)!
    .GetMethod("IndexHomes", BindingFlags.Static | BindingFlags.NonPublic)!
    .CreateDelegate<Func<IEnumerable<int>, int, Dictionary<int, int>>>();
var addressSlot = Model("InstructionOperands").GetMethod("AddressSlot", BindingFlags.Static | BindingFlags.NonPublic)!
    .CreateDelegate<Func<MethodDefinition, Instruction, IReadOnlyDictionary<int, int>, int?>>();
var storeSlot = Model("InstructionOperands").GetMethod("StoreSlot", BindingFlags.Static | BindingFlags.NonPublic)!
    .CreateDelegate<Func<MethodDefinition, Instruction, IReadOnlyDictionary<int, int>, int?>>();
var loadSlot = Model("InstructionOperands").GetMethod("LoadSlot", BindingFlags.Static | BindingFlags.NonPublic)!
    .CreateDelegate<Func<MethodDefinition, Instruction, IReadOnlyDictionary<int, int>, int?>>();
var homePositions = indexHomes([2, 1, 2], 2);
if (homePositions[2] != 2 || homePositions[1] != 3 || homePositions.ContainsKey(0))
    throw new Exception("Home positions lost first-match or missing-argument behavior");
var argumentMethod = new MethodDefinition("Arguments", Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
owner.Methods.Add(argumentMethod);
for (var argument = 0; argument < 3; argument++)
    argumentMethod.Parameters.Add(new ParameterDefinition("p" + argument,
        Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int32));
argumentMethod.Body.Variables.Add(new VariableDefinition(module.TypeSystem.Int32));
argumentMethod.Body.Variables.Add(new VariableDefinition(module.TypeSystem.Int32));
var storeArgument = Instruction.Create(OpCodes.Starg, argumentMethod.Parameters[1]);
var loadArgument = Instruction.Create(OpCodes.Ldarg, argumentMethod.Parameters[1]);
var addressArgument = Instruction.Create(OpCodes.Ldarga, argumentMethod.Parameters[1]);
foreach (var instruction in new[] { Instruction.Create(OpCodes.Ldc_I4_0), storeArgument, loadArgument,
    Instruction.Create(OpCodes.Pop), addressArgument, Instruction.Create(OpCodes.Pop), Instruction.Create(OpCodes.Ret) })
    argumentMethod.Body.Instructions.Add(instruction);
void ValidateArgument(Instruction instruction, Dictionary<int, int> positions) => validate.Invoke(null,
    [instruction, argumentMethod, new Dictionary<MethodDefinition, int> { [argumentMethod] = 0 },
        Index(argumentMethod), sites, null, null, positions, null, null]);
ValidateArgument(storeArgument, homePositions);
ValidateArgument(loadArgument, homePositions);
ValidateArgument(addressArgument, homePositions);
if (storeSlot(argumentMethod, storeArgument, homePositions) != 3 ||
    loadSlot(argumentMethod, loadArgument, homePositions) != 3 ||
    addressSlot(argumentMethod, addressArgument, homePositions) != 3)
    throw new Exception("A homed argument's store, load or address used the wrong frame slot");
var shortStore = Instruction.Create(OpCodes.Starg_S, argumentMethod.Parameters[1]);
if (storeSlot(argumentMethod, shortStore, homePositions) != 3 ||
    storeSlot(argumentMethod, addressArgument, homePositions) is not null ||
    storeSlot(argumentMethod, loadArgument, homePositions) is not null)
    throw new Exception("An argument store did not retain its original opcode and home");
var storeMacros = new[] { OpCodes.Stloc_0, OpCodes.Stloc_1, OpCodes.Stloc_2, OpCodes.Stloc_3 };
var loadMacros = new[] { OpCodes.Ldloc_0, OpCodes.Ldloc_1, OpCodes.Ldloc_2, OpCodes.Ldloc_3 };
for (int slot = 0; slot < loadMacros.Length; slot++)
    if (loadSlot(argumentMethod, Instruction.Create(loadMacros[slot]), homePositions) != slot)
        throw new Exception("A local load macro selected another slot");
foreach (var opcode in new[] { OpCodes.Ldloc, OpCodes.Ldloc_S })
    if (loadSlot(argumentMethod, Instruction.Create(opcode, argumentMethod.Body.Variables[1]), homePositions) != 1)
        throw new Exception("A local load operand lost its declared slot");
if (loadSlot(argumentMethod, loadArgument, new Dictionary<int, int>()) is not null ||
    loadSlot(argumentMethod, storeArgument, homePositions) is not null)
    throw new Exception("An unhomed argument or store was mistaken for a local load");
for (int slot = 0; slot < storeMacros.Length; slot++)
    if (storeSlot(argumentMethod, Instruction.Create(storeMacros[slot]), homePositions) != slot)
        throw new Exception("A local store macro selected another slot");
foreach (var opcode in new[] { OpCodes.Stloc, OpCodes.Stloc_S })
    if (storeSlot(argumentMethod, Instruction.Create(opcode, argumentMethod.Body.Variables[1]), homePositions) != 1)
        throw new Exception("A local store operand lost its declared slot");
foreach (var opcode in new[] { OpCodes.Ldloca, OpCodes.Ldloca_S })
    if (addressSlot(argumentMethod, Instruction.Create(opcode, argumentMethod.Body.Variables[1]), homePositions) != 1)
        throw new Exception("A local address did not retain its declared slot");
if (addressSlot(argumentMethod, Instruction.Create(OpCodes.Ldarga_S, argumentMethod.Parameters[1]), homePositions) != 3 ||
    addressSlot(argumentMethod, loadArgument, homePositions) is not null)
    throw new Exception("An argument load and a short address did not retain their distinct opcodes");
var argumentIndex = Model("MethodArguments").GetMethod("LoadIndex", BindingFlags.Static | BindingFlags.NonPublic)!
    .CreateDelegate<Func<MethodDefinition, Instruction, int?>>();
ValidateArgument(loadArgument, []);
if (argumentIndex(argumentMethod, loadArgument) != 1)
    throw new Exception("Unhomed loads no longer use the original argument");
try
{
    ValidateArgument(storeArgument, []);
    throw new Exception("A store without a home was admitted");
}
catch (TargetInvocationException error) when (error.InnerException is InvalidDataException rejected &&
    rejected.Message == "Missing parameter storage") { }
try
{
    ValidateArgument(addressArgument, []);
    throw new Exception("An address without a home was admitted");
}
catch (TargetInvocationException error) when (error.InnerException is InvalidDataException rejected &&
    rejected.Message == "Missing parameter storage") { }
Console.WriteLine("PASS home lookup preserves first positions, argument indexes and missing-home rejection");

// Outline generation reads the typed operation and its operands.
const BindingFlags Declared = BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public |
    BindingFlags.NonPublic;
Type Model(string name) => extractor.GetType("Nethermind.LeanCIL." + name, true)!;
object Make(string name, params object?[] arguments) => Activator.CreateInstance(Model(name), arguments)!;
object Named(string type, string value) => Enum.Parse(Model(type), value);
var bodyType = extractor.GetType("Nethermind.LeanCIL.ProofOutline", true)!.GetNestedType("Body",
    BindingFlags.NonPublic)!;
var scalarProfile = Model("FeatureProfile").GetMethod("Select", Declared)!.Invoke(null, ["scalar"]);
object OutlineMethod(MethodDefinition source, HashSet<Instruction> reachable, Dictionary<int, int> homes) =>
    Make("ProofOutline+Method", null, source, reachable, homes, scalarProfile, context,
        Index(source), sites, methods, null, null);
int Loops(object body) => ((System.Collections.IList)bodyType.GetMethod("Loops", Declared)!.Invoke(body, null)!).Count;
// An argument read is pure only when its declared type is no narrow integer: (int, byte) below.
var mixedArguments = new MethodDefinition("Mixed", Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int32);
mixedArguments.Parameters.Add(new ParameterDefinition("word", Mono.Cecil.ParameterAttributes.None,
    module.TypeSystem.Int32));
mixedArguments.Parameters.Add(new ParameterDefinition("small", Mono.Cecil.ParameterAttributes.None,
    module.TypeSystem.Byte));
owner.Methods.Add(mixedArguments);
var mixedCode = mixedArguments.Body.Instructions;
mixedCode.Add(Instruction.Create(OpCodes.Ldarg_0));
mixedCode.Add(Instruction.Create(OpCodes.Ldarg_S, mixedArguments.Parameters[1]));
mixedCode.Add(Instruction.Create(OpCodes.Ret));
mixedCode.Add(Instruction.Create(OpCodes.Call, mixedArguments));
var mixedLive = mixedCode.ToHashSet();
var mixedHomes = new Dictionary<int, int>();
var mixed = OutlineMethod(mixedArguments, mixedLive, mixedHomes);
bool Pure(int pc, bool plainReturn = true) =>
    (bool)mixed.GetType().GetMethod("PureAt", Declared)!.Invoke(mixed, [pc, plainReturn])!;
foreach (var encoding in new[] { OpCodes.Blt_S, OpCodes.Blt })
{
    var head = Instruction.Create(OpCodes.Ldc_I4_0);
    caller.Body.Instructions.Clear();
    foreach (var site in new[] { head, Instruction.Create(OpCodes.Ldc_I4_1), Instruction.Create(encoding, head),
        Instruction.Create(OpCodes.Ret) })
        caller.Body.Instructions.Add(site);
    var code = caller.Body.Instructions;
    var liveBranches = code.ToHashSet();
    var loopMethod = OutlineMethod(caller, liveBranches, []);
    var body = Activator.CreateInstance(bodyType, Declared, null, [loopMethod], null)!;
    if (Loops(body) != 1)
        throw new Exception("A conditional back edge is not found as a loop: " + encoding.Name);
    (System.Reflection.Metadata.ILOpCode Kind, int Target)? Branch(int pc) =>
        ((System.Reflection.Metadata.ILOpCode, int)?)loopMethod.GetType()
            .GetMethod("BranchAt", Declared)!.Invoke(loopMethod, [pc]);
    if (Branch(2) != (System.Reflection.Metadata.ILOpCode.Blt, 0) || Branch(0) is not null)
        throw new Exception("A short or long branch lost its original target");
    code[2].Operand = code[3];
    loopMethod = OutlineMethod(caller, liveBranches, []);
    if (Branch(2)?.Target != 3) throw new Exception("The new body index lost the changed CIL target");
    liveBranches.Remove(code[2]);
    if (Branch(2) is not null) throw new Exception("An unreachable branch contributed an outline edge");
}
var bitMethods = module.GetType("Examples.Bits").Methods;
foreach (var (methodName, width) in new (string, int?)[]
    { ("PrimitiveCounts64", 64), ("PrimitiveCountsNative", 64), ("PopulationNative", 32), ("RoundUp64", null) })
{
    var bitMethod = bitMethods.Single(candidate => candidate.Name == methodName);
    var instructions = bitMethod.Body.Instructions;
    var site = instructions.First(instruction => instruction.OpCode.Code == Code.Call);
    var pc = instructions.IndexOf(site);
    sitesType.GetMethod("AddModel", Declared)!.Invoke(sites, [site]);
    var liveCalls = instructions.ToHashSet();
    var outline = OutlineMethod(bitMethod, liveCalls, []);
    int? CountWidth() => (int?)outline.GetType().GetMethod("BitCountWidthAt", Declared)!.Invoke(outline, [pc]);
    if (CountWidth() != width) throw new Exception("Wrong bit-count result width for " + methodName);
    liveCalls.Remove(site);
    if (CountWidth() is not null) throw new Exception("An unreachable bit count was outlined");
    liveCalls.Add(site);
    var original = (MethodReference)site.Operand;
    site.Operand = new MethodReference(original.Name, original.ReturnType, owner);
    if (CountWidth() is not null) throw new Exception("An unrelated member was outlined as a bit count");
    site.Operand = original;
}
var fieldReader = module.GetType("Examples.Counter").Methods.Single(member => member.Name == "Read");
var fieldCode = fieldReader.Body.Instructions;
var fieldSite = fieldCode.Single(site => site.OpCode.Code == Code.Ldfld);
var live = fieldCode.ToHashSet();
var extractedReader = OutlineMethod(fieldReader, live, []);
var fieldAt = extractedReader.GetType().GetMethod("StructFieldAt", Declared)!;
object? Shape(Instruction site) => fieldAt.Invoke(extractedReader, [fieldCode.IndexOf(site)]);
if (!Equals(Shape(fieldSite), (Code.Ldfld, 0, 8, false, false)) || Shape(fieldCode[0]) is not null)
    throw new Exception("The outline did not resolve the compiled unsigned field load at its original site");
live.Remove(fieldSite);
if (Shape(fieldSite) is not null) throw new Exception("An unreachable struct field contributed an outline operand");
if (!Pure(0) || Pure(1) || !Pure(2) || Pure(2, plainReturn: false) || Pure(3))
    throw new Exception("The pure operations are no longer exactly the admitted unnarrowed ones");
mixedHomes.Add(0, 0);
if (Pure(0)) throw new Exception("A homed argument was stepped as a direct argument load");
mixedHomes.Clear();
mixedLive.Remove(mixedCode[0]);
if (Pure(0)) throw new Exception("An unreachable argument load contributed a pure step");
var unaligned = Model("UnsafeModels").GetMethod("UnalignedStorage", Declared)!;
Instruction TransferSite(string name) => module.GetType("Examples.UnalignedMemory").Methods
    .Single(method => method.Name == name).Body.Instructions.Single(site => site.OpCode.Code == Code.Call);
TypeReference? Storage(Instruction site, string name) =>
    (TypeReference?)unaligned.Invoke(null, [site, name, "x64"]);
foreach (var (name, expected) in new[] { ("ReadSigned", MetadataType.SByte), ("ReadHalf", MetadataType.Int16),
    ("ReadWord", MetadataType.UInt64), ("ReadPointerWord", MetadataType.UInt64) })
    if (Storage(TransferSite(name), "ReadUnaligned")?.MetadataType != expected)
        throw new Exception("Incorrect closed Unsafe.ReadUnaligned storage type for " + name);
var writeSite = TransferSite("WritePointerWord");
if (Storage(writeSite, "WriteUnaligned")?.MetadataType != MetadataType.UInt64 ||
    Storage(writeSite, "ReadUnaligned") is not null ||
    Storage(Instruction.Create(OpCodes.Callvirt, (MethodReference)writeSite.Operand), "WriteUnaligned") is not null ||
    Storage(TransferSite("ReadAlignedWord"), "Read") is not null ||
    Storage(TransferSite("ReadPointerAggregate"), "ReadUnaligned") is not null)
    throw new Exception("A transfer outline lost its opcode, direction, alignment or scalar type");
var outlineType = Model("ProofOutline");
var objectSites = new MethodDefinition("ObjectOperands", Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
owner.Methods.Add(objectSites);
var objectCode = objectSites.Body.Instructions;
objectCode.Add(Instruction.Create(OpCodes.Sizeof, module.TypeSystem.UInt32));
objectCode.Add(Instruction.Create(OpCodes.Ldobj, module.TypeSystem.Int16));
objectCode.Add(Instruction.Create(OpCodes.Stobj, module.TypeSystem.UInt64));
var objectLive = objectCode.ToHashSet();
var objectMethod = OutlineMethod(objectSites, objectLive, []);
(int? Bytes, int? ScalarWidth, bool Signed)? ObjectShape(int pc, Code op) =>
    ((int?, int?, bool)?)objectMethod.GetType().GetMethod("ObjectAt", Declared)!.Invoke(objectMethod, [pc, op]);
if (ObjectShape(0, Code.Sizeof) != (4, null, false) || ObjectShape(1, Code.Ldobj) != (null, 2, true) ||
    ObjectShape(2, Code.Stobj) != (null, 8, false) || ObjectShape(2, Code.Ldobj) is not null)
    throw new Exception("An object outline lost its original opcode, width or signedness");
objectLive.Remove(objectCode[0]);
if (ObjectShape(0, Code.Sizeof) is not null)
    throw new Exception("An unreachable sizeof contributed a literal to the outline");

var readsWidth = outlineType.GetNestedType("LoopOutline", BindingFlags.NonPublic)!.GetMethod("ReadsWidth", Declared)!;
(object Method, int Pc, Instruction Site) TransferOutline(string name)
{
    var method = module.GetType("Examples.UnalignedMemory").Methods.Single(candidate => candidate.Name == name);
    var code = method.Body.Instructions;
    var site = TransferSite(name);
    return (OutlineMethod(method, code.ToHashSet(), []),
        code.IndexOf(site), site);
}
bool Reads(string name, int width)
{
    var (method, pc, site) = TransferOutline(name);
    return (bool)readsWidth.Invoke(null, [method, pc, site, "x64", width])!;
}
var scalarStore = outlineType.GetMethod("ScalarStore", Declared)!;
(int Width, string Lemma)? Store(string name)
{
    var (method, pc, site) = TransferOutline(name);
    return ((int, string)?)scalarStore.Invoke(null, [method, pc, site, "x64"]);
}
if (!Reads("ReadWord", 8) || Reads("ReadWord", 4) || Reads("ReadSigned", 1) || Reads("ReadHalf", 2) ||
    Store("WritePointerWord") != (8, "transfer_i64_of_write") || Store("WriteHalf") != (2, "transfer_i32_of_write") ||
    Store("ReadWord") is not null || Store("WritePointerAggregate") is not null)
    throw new Exception("The loop outline selected an incorrect scalar read width or store theorem");
var offsetModel = Model("UnsafeModels").GetMethod("Offset", Declared)!;
(ulong Stride, bool Signed)? Offset(Instruction site) =>
    ((ulong, bool)?)offsetModel.Invoke(null, [site, "x64"]);
var pointers = module.GetType("Examples.UnsafeReferences");
Instruction PointerCall(string name) => pointers.Methods.Single(method => method.Name == name)
    .Body.Instructions.Single(site => site.OpCode.Code == Code.Call);
var subtract = PointerCall("SubtractPointer");
if (Offset(subtract) != (ulong.MaxValue - 7, true) || Offset(PointerCall("AddPointer")) != (8UL, true) ||
    Offset(Instruction.Create(OpCodes.Callvirt, (MethodReference)subtract.Operand)) is not null ||
    Offset(TransferSite("ReadWord")) is not null)
    throw new Exception("Incorrect displacement for a retained Unsafe call");
var constants = new MethodDefinition("Constants", Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
owner.Methods.Add(constants);
var literals = constants.Body.Instructions;
foreach (var literal in new[] { Instruction.Create(OpCodes.Ldc_I4_M1), Instruction.Create(OpCodes.Ldc_I4_0),
    Instruction.Create(OpCodes.Ldc_I4_8), Instruction.Create(OpCodes.Ldc_I4_S, (sbyte)-3),
    Instruction.Create(OpCodes.Ldc_I4, 5), Instruction.Create(OpCodes.Ldc_I8, long.MinValue) })
    literals.Add(literal);
var liveLiterals = literals.ToHashSet();
var literalMethod = OutlineMethod(constants, liveLiterals, []);
(int Width, long Value, bool Numeral)? Literal(int pc) =>
    ((int, long, bool)?)literalMethod.GetType().GetMethod("ConstantAt", Declared)!.Invoke(literalMethod, [pc]);
(int, long, bool)[] expectedLiterals = [(32, -1, false), (32, 0, true), (32, 8, true), (32, -3, false),
    (32, 5, false), (64, long.MinValue, false)];
for (var pc = 0; pc < expectedLiterals.Length; pc++)
    if (Literal(pc) != expectedLiterals[pc]) throw new Exception("Incorrect original literal at " + pc);
liveLiterals.Remove(literals[0]);
if (Literal(0) is not null) throw new Exception("An unreachable literal contributed an outline operand");
Console.WriteLine("PASS typed operations preserve outline operands, argument kinds and tail-call targets");

// The extractor's narrowing table, which the outline readers refuse arguments by, states for every primitive
// head the narrowing Lean's declaredNarrow gives it (pinned in Tests/ResolutionFacts.lean); an admitted enum
// narrows as its underlying type on both sides.
var narrowOf = extractor.GetType("Nethermind.LeanCIL.LeanEmitter", true)!
    .GetMethod("Narrow", BindingFlags.Static | BindingFlags.NonPublic)!;
string? NarrowName(TypeReference type) => narrowOf.Invoke(null, [type])?.ToString();
var system = module.TypeSystem;
foreach (var (head, narrowing) in new (TypeReference, string?)[]
{
    (system.Boolean, "Unsigned8"), (system.Char, "Unsigned16"), (system.SByte, "Signed8"), (system.Byte, "Unsigned8"),
    (system.Int16, "Signed16"), (system.UInt16, "Unsigned16"), (system.Int32, null), (system.UInt32, null),
    (system.Int64, null), (system.UInt64, null), (system.IntPtr, null), (system.UIntPtr, null),
    (system.Single, null), (system.Double, null)
})
    if (NarrowName(head) != narrowing)
        throw new Exception(
            $"{head.FullName} narrows as {NarrowName(head) ?? "nothing"}, not {narrowing ?? "nothing"}");
var enums = module.Types.Where(type => type.IsEnum).ToArray();
if (enums.Length == 0) throw new Exception("The examples declare no enum to compare narrowing on");
foreach (var enumeration in enums)
{
    var storage = enumeration.Fields.Single(field => !field.IsStatic).FieldType;
    if (NarrowName(enumeration) != NarrowName(storage))
        throw new Exception($"{enumeration.FullName} does not narrow as its underlying {storage.FullName}");
}
Console.WriteLine(
    $"PASS argument narrowing agrees with declaredNarrow on 14 primitive heads and {enums.Length} enums");

// Outline categories, calls and targets come from source CIL and its bindings.
var sourceFiles = Directory.GetFiles(At("Extractor"), "*.cs")
    .Concat(Directory.GetFiles(At("scripts"), "*.cs", SearchOption.AllDirectories)
        .Where(path => !Path.GetFileName(path).StartsWith("Test", StringComparison.Ordinal) &&
            !path.Replace('\\', '/').Contains("/bin/", StringComparison.Ordinal) &&
            !path.Replace('\\', '/').Contains("/obj/", StringComparison.Ordinal)))
    .ToDictionary(path => Path.GetRelativePath(Root, path).Replace('\\', '/'), File.ReadAllText);
var constructors = RenderedLeanReaders.Constructors(File.ReadLines(At("CIL/Instructions.lean")));
foreach (var rendered in new[] { "ret", "ldloc", "switch", "br", "brtrue", "call", "callvirt" })
    if (!constructors.Contains(rendered)) throw new Exception("Missing CIL instruction ." + rendered);
var readers = RenderedLeanReaders.Scan(sourceFiles, constructors);
(string File, int Reads, string Reason)[] allowedReaders =
[
    ("scripts/Consumer/WorkspaceAndComponents.cs", 2,
        "the component splitter cuts module text at declaration boundaries"),
    ("scripts/Checking/VerifyReports.cs", 1, "reads the source location table of Symbols.lean, not an instruction"),
    ("scripts/BenchmarkExternalIdentities.cs", 1, "reads identity byte arrays from baseline extractions"),
];
var actualReaders = readers.Where(finding => finding.Kind == "reads generated Lean")
    .GroupBy(finding => finding.File).Select(group => (group.Key, group.Count())).Order().ToArray();
var expectedReaders = allowedReaders.Select(entry => (entry.File, entry.Reads)).Order().ToArray();
if (!actualReaders.SequenceEqual(expectedReaders) || readers.Any(finding => finding.Kind != "reads generated Lean"))
    throw new Exception("Stages read generated Lean text outside the allowed list:\n" +
        string.Join("\n", readers.Select(finding => $"{finding.File}:{finding.Line}: {finding.Kind}")));
// Each rule must fail on a scratch source, so that a weakened pattern cannot pass unnoticed.
foreach (var (scratchFile, scratchText, rule) in new (string, string, string)[]
{
    ("Extractor/Scratch.cs", "var calls = Regex.Matches(emitted, @\"^\\s*\\.call \\d+\");",
        "reads generated Lean"),
    ("Extractor/Scratch.cs", "if (line.StartsWith(\".ret\", StringComparison.Ordinal)) returns++;",
        "reads generated Lean"),
    ("Extractor/Scratch.cs", "var bodies = Regex.Matches(module, @\"^def method\\d+ : Method := \");",
        "reads generated Lean"),
    ("Extractor/Scratch.cs", "var text = op.ToLean(); // parsed below",
        "renders an instruction"),
    ("Extractor/ProofOutlineLoops.cs", "if (op.ToLean().StartsWith(\".br\")) return Stop(\"x\");",
        "renders an instruction"),
    ("Extractor/LeanEmitter.cs", "var first = ops.Select(op => op.ToLean()).First(text => text.Contains(\"x\"));",
        "renders an instruction"),
    ("Extractor/LeanEmitter.cs", "if (op.Link(callee).Contains(target)) return true;",
        "searches a rendered link"),
})
    if (!RenderedLeanReaders.Scan(new Dictionary<string, string> { [scratchFile] = scratchText }, constructors)
            .Any(finding => finding.Kind == rule))
        throw new Exception("Not found as " + rule + ": " + scratchText);
if (RenderedLeanReaders.Scan(new Dictionary<string, string> { ["Extractor/Scratch.cs"] =
        "var calls = operations.Count(operation => operation is Call);" }, constructors).Count != 0)
    throw new Exception("A typed read of calls was reported");
Console.WriteLine("PASS no stage reads opcode, call or target information back from generated Lean text");

/// <summary>Finds code that reads generated Lean text or reads back what an Operation renders.</summary>
static partial class RenderedLeanReaders
{
    internal sealed record Finding(string File, int Line, string Kind);

    /// <summary>Files that serialize method links.</summary>
    static readonly string[] Emitters = ["Extractor/LeanEmitter.cs", "Extractor/TemplateEmitter.cs"];

    [GeneratedRegex(@"\| ([a-z][A-Za-z0-9_]*)")]
    private static partial Regex RenderedConstructor { get; }

    const string SearchMethods =
        "Contains|StartsWith|EndsWith|IndexOf|Split|Matches|Replace|IsMatch|Match|GeneratedRegex|new Regex";

    [GeneratedRegex($"""(?:{SearchMethods})\((?<rest>.*)$""")]
    private static partial Regex SearchCall { get; }

    const string DeclarationKeywords = "def|theorem|lemma|namespace|structure|instance";

    [GeneratedRegex($"""
        "[^"]*(?:\b(?:{DeclarationKeywords})\s*\(?[A-Za-z.]|method\\?d|method\[0-9\])[^"]*"
        """)]
    private static partial Regex GeneratedDeclaration { get; }

    const string RenderedReceivers = """op|operation|ops\[\w+\]|values\[\w+\]""";

    [GeneratedRegex($"""\b(?:{RenderedReceivers})\.ToLean\(|new Unadmitted\(.*\)\.ToLean\(""")]
    private static partial Regex RenderedOperation { get; }

    /// <summary>A dotted name, with its dot escaped or not, that no word or dot precedes.</summary>
    [GeneratedRegex(@"(?<![\w.])\\?\.(?<name>\w+)\b")]
    private static partial Regex DottedName { get; }

    /// <summary>Whether text holds a string literal that names one of the constructors after a dot.</summary>
    static bool NamesConstructor(string text, HashSet<string> constructors) =>
        DottedName.Matches(text).Any(match => constructors.Contains(match.Groups["name"].Value) &&
            text.LastIndexOf('"', match.Index) >= 0 && text.IndexOf('"', match.Index + match.Length) >= 0);

    /// <summary>The constructors of the executable instruction type in Lean.</summary>
    internal static string[] Constructors(IEnumerable<string> lines) =>
        [.. lines.SkipWhile(line => line != "inductive Instruction where")
            .TakeWhile(line => !line.StartsWith("  deriving ", StringComparison.Ordinal))
            .Where(line => line.StartsWith("  | ", StringComparison.Ordinal))
            .SelectMany(line => RenderedConstructor.Matches(line).Select(match => match.Groups[1].Value)).Distinct()];

    /// <summary>One finding per line that reads generated Lean or misuses a rendered operation.</summary>
    internal static List<Finding> Scan(IReadOnlyDictionary<string, string> files, string[] constructors)
    {
        var rendered = constructors.ToHashSet(StringComparer.Ordinal);
        var found = new List<Finding>();
        foreach (var (file, text) in files)
        {
            var lines = text.Split('\n');
            for (var index = 0; index < lines.Length; index++)
            {
                var line = lines[index];
                var search = SearchCall.Match(line);
                var searched = search.Success && (GeneratedDeclaration.IsMatch(search.Groups["rest"].Value) ||
                    NamesConstructor(search.Groups["rest"].Value, rendered));
                if (searched) found.Add(new(file, index + 1, "reads generated Lean"));
                if (RenderedOperation.IsMatch(line)) found.Add(new(file, index + 1, "renders an instruction"));
                if (!line.Contains("op.Link(", StringComparison.Ordinal)) continue;
                if (!Emitters.Contains(file)) found.Add(new(file, index + 1, "renders a link outside emission"));
                else if (search.Success) found.Add(new(file, index + 1, "searches a rendered link"));
            }
        }
        return found;
    }
}
