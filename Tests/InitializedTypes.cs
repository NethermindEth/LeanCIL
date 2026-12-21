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

// A static constructor that only stores fresh instances of field-less classes into its own readonly fields needs no
// assumption.
// Each mutation gives the constructor or a created class an observable effect, which brings the assumption back.
const string singletons = "FreshSingletons::Twice(ulong)";
Run(Command(singletons));
Run([.. cli, "check", output]);
if (JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(manifestPath)).GetProperty("initializedTypes")
    .GetArrayLength() != 0)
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
