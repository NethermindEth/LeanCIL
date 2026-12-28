#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;

var cli = new[] { "dotnet", ExtractorPath };
var assembly = At("Examples/Assembly/bin/Examples.dll");
var output = At("artifacts/InitializedTypes");
string[] Command(string method, params string[] types) =>
    [.. cli, "extract", assembly, method, output,
        .. types.SelectMany(type => new[] { "--assume-initialized", type })];

void Reject(string[] command, string marker)
{
    var result = Execute(command);
    if (result.Code != 1 || !result.Output.Contains(marker))
        throw new InvalidOperationException("Expected rejection: " + result.Output);
}

const string type = "Examples.InitializedTypes";
const string add = "InitializedTypes::Add(ulong,ulong)";
Reject(Command(add), "--assume-initialized Examples.InitializedTypes;");
Reject(Command(add, "Examples.Arithmetic"), "type with a static constructor");
Reject(Command(add, type, type), "Duplicate initialization assumption");
Reject(Command("InitializedTypes::.cctor()", type), "static initialisation");
Reject(Command("InitializedTypes::ReadConstant()"), "static initialisation");
Run(Command("InitializedTypes::ReadConstant()", type));
Run([.. cli, "check", output]);
Reject(Command("InitializedTypes::CallHelper(ulong)", type), "--assume-initialized Examples.InitializedHelper;");
Run(Command("InitializedTypes::CallHelper(ulong)", type, "Examples.InitializedHelper"));
Run([.. cli, "check", output]);
Run(Command(add, type));
Reject(Command("InitializedValue::Read(Examples.InitializedValue&)"), "static initialisation");
Run(Command("InitializedValue::Read(Examples.InitializedValue&)", "Examples.InitializedValue"));
Run([.. cli, "check", output]);
Run(Command(add, type));
Run([.. cli, "check", output]);
Reject([.. cli, "check", output, "--assume-initialized", "Examples.InitializedHelper"], "assumptions differ");
var manifestPath = Path.Combine(output, "identity.json");
var original = File.ReadAllText(manifestPath);
File.WriteAllText(manifestPath, original.Replace("\"Examples.InitializedTypes\"", "\"Examples.InitializedHelper\""));
Reject([.. cli, "check", output], "static initialisation");
File.WriteAllText(manifestPath, original);
var manifest = JsonSerializer.Deserialize<JsonElement>(original);
if (manifest.GetProperty("initializedTypes")[0].GetString() != type ||
    !File.ReadAllText(Path.Combine(output, "Extracted.lean")).Contains("def Extracted.initializedTypes"))
    throw new InvalidOperationException("Initialization assumption missing from generated artifacts.");
var verified = Run([.. cli, "verify", output, "--proof", At("Examples/Proofs/Add.lean")]);
if (!verified.Contains("Caller assumption: " + type))
    throw new InvalidOperationException("Verification omitted initialization precondition.");
var report = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "verified.json")));
if (report.GetProperty("initializedTypes")[0].GetString() != type)
    throw new InvalidOperationException("Verification report omitted initialization precondition.");
Console.WriteLine("PASS initialization opt-in, helper boundaries, readonly static reads, artifact identity and proof reporting");

const string singletons = "FreshSingletons::Twice(ulong)";
// Proof measurement needs the original extraction alongside its verification record.
var singletonOutput = Path.Combine(output, "FreshSingletons");
Run([.. cli, "extract", assembly, singletons, singletonOutput]);
Run([.. cli, "check", singletonOutput]);
var singletonManifest = File.ReadAllText(Path.Combine(singletonOutput, "identity.json"));
var singletonIdentity = JsonSerializer.Deserialize<JsonElement>(singletonManifest);
if (singletonIdentity.GetProperty("initializedTypes").GetArrayLength() != 0)
{
    throw new InvalidOperationException("An unobservable static constructor recorded an initialization assumption.");
}

foreach (var mutation in new[] { "foreignField", "mutableField", "extraInstruction", "instanceField", "finalizer",
    "ownInitializer", "constructorWork" })
{
    var mutated = Path.Combine(output, "Mutated-" + mutation);
    Directory.CreateDirectory(mutated);
    var dll = Path.Combine(mutated, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var owner = module.GetType("Examples.FreshSingletons");
        var marker = module.GetType("Examples.SingletonMarker");
        var initializer = owner.Methods.Single(method => method.IsConstructor && method.IsStatic).Body;
        var constructor = marker.Methods.Single(method => method.IsConstructor && !method.IsStatic).Body;
        var backing = owner.Fields.Single(field => field.Name == "<Marker>k__BackingField");
        switch (mutation)
        {
            case "foreignField":
                initializer.Instructions[1].Operand = module.ImportReference(
                    module.GetType("Examples.InitializedHelper").Fields.Single(field => field.Name == "Constant"));
                break;
            case "mutableField":
                backing.IsInitOnly = false;
                break;
            case "extraInstruction":
                initializer.Instructions.Insert(initializer.Instructions.Count - 1, Instruction.Create(OpCodes.Nop));
                break;
            case "instanceField":
                marker.Fields.Add(new FieldDefinition("count", Mono.Cecil.FieldAttributes.Public,
                    module.TypeSystem.Int32));
                break;
            case "finalizer":
                var finalizer = new MethodDefinition("Finalize", Mono.Cecil.MethodAttributes.Family |
                    Mono.Cecil.MethodAttributes.Virtual | Mono.Cecil.MethodAttributes.HideBySig,
                    module.TypeSystem.Void);
                finalizer.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
                marker.Methods.Add(finalizer);
                break;
            case "ownInitializer":
                var markerInitializer = new MethodDefinition(".cctor", Mono.Cecil.MethodAttributes.Private |
                    Mono.Cecil.MethodAttributes.Static | Mono.Cecil.MethodAttributes.SpecialName |
                    Mono.Cecil.MethodAttributes.RTSpecialName | Mono.Cecil.MethodAttributes.HideBySig,
                    module.TypeSystem.Void);
                markerInitializer.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
                marker.Methods.Add(markerInitializer);
                break;
            case "constructorWork":
                constructor.Instructions.Insert(0, Instruction.Create(OpCodes.Nop));
                break;
            default:
                throw new InvalidOperationException("Unknown static constructor mutation: " + mutation);
        }
        module.Write(dll);
    }
    Reject([.. cli, "extract", dll, singletons, mutated], "--assume-initialized Examples.FreshSingletons;");
    Console.WriteLine("PASS observable static constructor needs an assumption: " + mutation);
}
Console.WriteLine("PASS unobservable static constructors need no initialization assumption");

CheckGenericInitializer(nested: false);
CheckGenericInitializer(nested: true);
CheckUnpinnedInitializer();
CheckSingletonGetter("Direct");
CheckSingletonGetter("OtherClass", "fresh instance of the exact fieldless class");
CheckSingletonGetter("Null", "fresh instance of the exact fieldless class");
CheckSingletonGetter("Address", "slot address is taken");
CheckSingletonGetter("ExtraWork", "fresh instance of the exact fieldless class");
CheckSingletonGetter("Mutable", "Unsupported static field load");
CheckSingletonGetter("NonGetter", "Unsupported type: Examples.SingletonTag");
CheckSingletonGetter("OtherConsumer", "Unsupported singleton use");
CheckSingletonGetter("Caller", "Unsupported singleton use");
CheckSingletonGetter("GenericGetter", "Unsupported type: Examples.SingletonTag");
CheckSingletonGetter("OwnerFinalizer", "Expected a private singleton closed over one local value type.");
CheckSingletonGetter("SpanArgument", "Unsupported by-value struct with span fields: Examples.ByteCursor");
CheckSingletonGetter("UnpinnedField");

string SingletonAssembly(string scenario, string directory)
{
    Directory.CreateDirectory(directory);
    var dll = Path.Combine(directory, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var owner = module.GetType("Examples.FreshSingletons");
        var tag = owner.Properties.Single(property => property.Name == "Tag");
        var field = owner.Fields.Single(candidate => candidate.Name == "<Tag>k__BackingField");
        var closed = new GenericInstanceType(module.GetType("Examples.SingletonTag`1"));
        closed.GenericArguments.Add(module.GetType(
            scenario == "SpanArgument" ? "Examples.ByteCursor" : "Examples.InitializedValue"));
        tag.PropertyType = tag.GetMethod.ReturnType = field.FieldType = closed;
        var initializer = owner.Methods.Single(method => method.IsConstructor && method.IsStatic).Body;
        var store = initializer.Instructions.Single(instruction => instruction.Operand == field);
        var create = store.Previous;
        if (scenario != "OtherClass")
        {
            create.Operand = new MethodReference(".ctor", module.TypeSystem.Void, closed) { HasThis = true };
        }
        switch (scenario)
        {
            case "Null":
                initializer.GetILProcessor().Replace(create, Instruction.Create(OpCodes.Ldnull));
                break;
            case "Address":
            case "OtherConsumer":
                var body = owner.Methods.Single(method => method.Name == "Twice").Body;
                var load = scenario == "Address" ? OpCodes.Ldsflda : OpCodes.Ldsfld;
                body.Instructions.Insert(0, Instruction.Create(load, field));
                body.Instructions.Insert(1, Instruction.Create(OpCodes.Pop));
                break;
            case "ExtraWork":
                initializer.Instructions.Insert(0, Instruction.Create(OpCodes.Nop));
                break;
            case "Mutable":
                field.IsInitOnly = false;
                break;
            case "NonGetter":
                tag.GetMethod.Body.Instructions.Insert(0, Instruction.Create(OpCodes.Nop));
                break;
            case "Caller":
                AddStatic("Touch", module.TypeSystem.Void, Instruction.Create(OpCodes.Call, tag.GetMethod),
                    Instruction.Create(OpCodes.Pop));
                break;
            case "GenericGetter":
                var generic = AddStatic("Get", closed, Instruction.Create(OpCodes.Ldsfld, field));
                generic.GenericParameters.Add(new GenericParameter("T", generic));
                break;
            case "OwnerFinalizer":
                var finalizer = new MethodDefinition("Finalize", MethodAttributes.Family | MethodAttributes.Virtual |
                    MethodAttributes.HideBySig, module.TypeSystem.Void);
                finalizer.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
                owner.Methods.Add(finalizer);
                break;
            case "SpanArgument":
                const GenericParameterAttributes allowsRefStruct = (GenericParameterAttributes)0x20;
                module.GetType("Examples.SingletonTag`1").GenericParameters.Single().Attributes |= allowsRefStruct;
                break;
            case "UnpinnedField":
                var vendor = new AssemblyNameReference("Vendor", new Version(1, 0, 0, 0));
                module.AssemblyReferences.Add(vendor);
                var version = new FieldReference("Version", module.TypeSystem.Int32,
                    new TypeReference("Vendor", "Settings", module, vendor));
                AddStatic("Read", new ByReferenceType(module.TypeSystem.Int32),
                    Instruction.Create(OpCodes.Ldsflda, version));
                break;
        }
        MethodDefinition AddStatic(string name, TypeReference result, params Instruction[] code)
        {
            var added = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, result);
            foreach (var instruction in code)
            {
                added.Body.Instructions.Add(instruction);
            }
            added.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
            owner.Methods.Add(added);
            return added;
        }
        module.Write(dll);
    }
    return dll;
}

void CheckSingletonGetter(string scenario, string? rejection = null)
{
    var directory = Path.Combine(output, "Getter-" + scenario);
    var dll = SingletonAssembly(scenario, directory);
    var method = scenario switch
    {
        "OtherConsumer" => singletons,
        "Caller" => "FreshSingletons::Touch()",
        "GenericGetter" => "FreshSingletons::Get()",
        _ => "FreshSingletons::get_Tag()"
    };
    string[] command = [.. cli, "extract", dll, method, directory,
        .. scenario == "GenericGetter" ? ["--type-argument", "Examples.InitializedValue"] : Array.Empty<string>()];
    string[] initialized = [.. command, "--assume-initialized", "Examples.FreshSingletons"];
    if (rejection is not null)
    {
        Reject(initialized, rejection);
        return;
    }
    Run(command);
    Run([.. cli, "check", directory]);
    var identity = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(directory, "identity.json")));
    var slots = identity.GetProperty("opaqueStaticValues");
    if (identity.GetProperty("initializedTypes").GetArrayLength() != 0 || slots.GetArrayLength() != 1 ||
        !slots[0].GetString()!.Contains("SingletonTag`1<Examples.InitializedValue>"))
    {
        throw new InvalidOperationException("The direct getter must retain its closed caller-bound field.");
    }
    // The certificate and the static field evidence hold only if Lean accepts the emitted module.
    if (Run(["lake", "env", "lean", Path.Combine(directory, "Extracted.lean")], cwd: FixturePackage())
        .Contains("sorryAx", StringComparison.Ordinal))
    {
        throw new InvalidOperationException("The singleton extraction depends on sorryAx.");
    }
    Run(initialized);
    Run([.. cli, "check", directory]);
}

void CheckGenericInitializer(bool nested)
{
    var directory = Path.Combine(output, nested ? "Nested" : "Self");
    Directory.CreateDirectory(directory);
    var dll = Path.Combine(directory, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var owner = module.GetType("Examples.SingletonTag`1");
        owner.IsBeforeFieldInit = false;
        var original = module.GetType("Examples.FreshSingletons");
        var twice = original.Methods.Single(method => method.Name == "Twice");
        original.Methods.Remove(twice);
        owner.Methods.Add(twice);
        var current = new GenericInstanceType(owner);
        current.GenericArguments.Add(owner.GenericParameters[0]);
        var created = new GenericInstanceType(owner);
        created.GenericArguments.Add(nested ? current : owner.GenericParameters[0]);
        var field = new FieldDefinition("Instance", FieldAttributes.Static | FieldAttributes.InitOnly, created);
        owner.Fields.Add(field);
        var initializer = new MethodDefinition(".cctor", MethodAttributes.Private | MethodAttributes.Static |
            MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, module.TypeSystem.Void);
        owner.Methods.Add(initializer);
        var il = initializer.Body.GetILProcessor();
        il.Emit(OpCodes.Newobj, new MethodReference(".ctor", module.TypeSystem.Void, created) { HasThis = true });
        il.Emit(OpCodes.Stsfld, new FieldReference(field.Name, created, current));
        il.Emit(OpCodes.Ret);
        module.Write(dll);
    }
    string[] command = [.. cli, "extract", dll, "Examples.SingletonTag`1::Twice(ulong)", directory,
        "--type-argument", "System.UInt64"];
    if (nested)
    {
        Reject(command, "--assume-initialized Examples.SingletonTag`1;");
    }
    else
    {
        Run(command);
    }
}

void CheckUnpinnedInitializer()
{
    var directory = Path.Combine(output, "Unpinned");
    Directory.CreateDirectory(directory);
    var dll = Path.Combine(directory, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var external = new AssemblyNameReference("Unpinned", new Version(1, 0, 0, 0));
        module.AssemblyReferences.Add(external);
        var marker = new TypeReference("Other", "Marker", module, external);
        var owner = module.GetType("Examples.FreshSingletons");
        var initializer = owner.Methods.Single(method => method.IsConstructor && method.IsStatic);
        initializer.Body.Instructions[0].Operand =
            new MethodReference(".ctor", module.TypeSystem.Void, marker) { HasThis = true };
        owner.Fields.Single(field => field.Name == "<Marker>k__BackingField").FieldType = marker;
        module.Write(dll);
    }
    string[] command = [.. cli, "extract", dll, singletons, directory];
    Reject(command, "--assume-initialized Examples.FreshSingletons;");
    Run([.. command, "--assume-initialized", "Examples.FreshSingletons"]);
}
