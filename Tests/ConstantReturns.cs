#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/FixtureFailures.cs
#:property AssemblyName=LeanCIL.IdentityTests
#:project ../Extractor/Extractor.csproj
#:package Mono.Cecil

extern alias IdentityExtractor;

using System.Runtime.CompilerServices;
using System.Security.Cryptography;
using Mono.Cecil;
using Mono.Cecil.Cil;
using IdentityExtractor::Nethermind.LeanCIL;

// The Boolean word a call folds to is remembered between callers. It must be the word its callee has when it is
// read alone, whichever callers, profiles and call cycles were certified before it.
const int Links = 128;
var root = Path.GetFullPath(Path.Combine(Path.GetDirectoryName(Source())!, ".."));
var image = WriteFixture(Path.Combine(root, "Examples/Assembly/bin/Examples.dll"));
var imageHash = Convert.ToHexStringLower(SHA256.HashData(image));
var scalar = FeatureProfile.Select("scalar");
var avx2 = FeatureProfile.Select("x64-v3");

CheckCycle();
CheckProfiles();
CheckRefusal();
CheckChain();

// `Entered` returns true and calls `Reentered`, which returns what `Entered` does. While `Entered` is being
// certified `Reentered` is unknown, but read alone it is true.
void CheckCycle()
{
    foreach (var order in new string[][] { ["Entered", "Reentered"], ["Reentered", "Entered"],
        ["Entered", "Reentered", "Entered"] })
    {
        using var pins = new PinnedAssemblies(image, imageHash, []);
        foreach (var callee in order) Require(Read(pins, callee, scalar) == true, $"{callee} depends on its callers");
    }
    Console.WriteLine("PASS a callee on a call cycle has the same word whichever member was read first");
}

void CheckProfiles()
{
    using var pins = new PinnedAssemblies(image, imageHash, []);
    foreach (var profile in new[] { scalar, avx2, scalar })
        Require(Read(pins, "Avx2Supported", profile) == (profile == avx2), "A word was read under another profile");
    Console.WriteLine("PASS a feature query follows the profile of each reader");
}

// Closing the generic calls of a body can turn a refusal into a word.
void CheckRefusal()
{
    using var pins = new PinnedAssemblies(image, imageHash, []);
    Require(Read(pins, "Refused", scalar) is null, "A refused callee has a word");
    var refused = Method(pins, "Refused").Body.Instructions;
    refused[0].Operand = refused[1];
    Require(Read(pins, "Refused", scalar) == true, "A refusal was remembered");
    Console.WriteLine("PASS a refused callee is read again after its body changes");
}

// Extraction certifies every method of a call chain, so each link must be certified once and not once per caller.
void CheckChain()
{
    long Allocated(int links)
    {
        using var pins = new PinnedAssemblies(image, imageHash, []);
        // Resolve and warm the shared types, so that only the links are counted.
        Require(Read(pins, "Avx2Supported", scalar) == false, "Unexpected feature");
        var before = GC.GetAllocatedBytesForCurrentThread();
        for (var link = links; link > 0; link--)
            Require(Read(pins, "Link" + link, scalar) == true, "A link lost its word");
        return GC.GetAllocatedBytesForCurrentThread() - before;
    }

    Allocated(8);
    var (shorter, longer) = (Allocated(Links / 2), Allocated(Links));
    Require(longer < 3 * shorter, $"Twice the links allocated {longer} bytes after {shorter}");
    Console.WriteLine($"PASS certifying {Links / 2} and {Links} chained callees allocates {shorter} and " +
        $"{longer} bytes");
}

static MethodDefinition Method(PinnedAssemblies pins, string name) =>
    pins.Selected.GetType("Fixture.ConstantReturns").Methods.Single(method => method.Name == name);

// The word that `callee`'s caller reads for its call.
static bool? Read(PinnedAssemblies pins, string callee, FeatureProfile profile)
{
    var caller = Method(pins, "Calls" + callee);
    var call = caller.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Call);
    return ConstantReturns.Of(caller, call, () => new(caller), profile);
}

static byte[] WriteFixture(string source)
{
    using var module = ModuleDefinition.ReadModule(source);
    var type = new TypeDefinition("Fixture", "ConstantReturns", TypeAttributes.Public | TypeAttributes.Abstract |
        TypeAttributes.Sealed, module.TypeSystem.Object);
    module.Types.Add(type);

    MethodDefinition Add(string name, params Instruction[] body)
    {
        var method = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static,
            module.TypeSystem.Boolean);
        foreach (var instruction in body) method.Body.Instructions.Add(instruction);
        type.Methods.Add(method);
        return method;
    }

    static Instruction Call(MethodReference callee) => Instruction.Create(OpCodes.Call, callee);
    static Instruction Return() => Instruction.Create(OpCodes.Ret);
    static Instruction True() => Instruction.Create(OpCodes.Ldc_I4_1);

    var entered = Add("Entered", Instruction.Create(OpCodes.Pop), True(), Return());
    var reentered = Add("Reentered", Call(entered), Return());
    entered.Body.Instructions.Insert(0, Call(reentered));

    var supported = module.GetMemberReferences().OfType<MethodReference>().Single(method =>
        method.Name == "get_IsSupported" && method.DeclaringType.FullName == "System.Runtime.Intrinsics.X86.Avx2");
    Add("Avx2Supported", Call(supported), Return());

    // The branch enters the instruction after its prefix, which certification refuses.
    var address = Instruction.Create(OpCodes.Ldelema, module.TypeSystem.Int32);
    var refused = Add("Refused", True(), Return(), Instruction.Create(OpCodes.Readonly), address, Return());
    refused.Body.Instructions.Insert(0, Instruction.Create(OpCodes.Br, address));

    var link = Add("Link0", True(), Return());
    for (var index = 1; index <= Links; index++) link = Add("Link" + index, Call(link), Return());

    foreach (var callee in type.Methods.ToArray()) Add("Calls" + callee.Name, Call(callee), Return());
    using var output = new MemoryStream();
    module.Write(output);
    return output.ToArray();
}

static void Require(bool condition, string message)
{
    if (!condition) throw new InvalidOperationException(message);
}

static string Source([CallerFilePath] string path = "") => path;
