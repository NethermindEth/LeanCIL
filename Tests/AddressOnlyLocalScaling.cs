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

using System.Collections;
using System.Diagnostics;
using System.Reflection;
using System.Text;

// A method with L locals that may only be addressed and I instructions is admitted in O(L + I); a scan of
// the body per such local costs O(L * I), quadratic when both grow with the method.
const int SmallLocals = 4000;
const int LargeLocals = 16000;
// Per-local admission time may at most double from the small to the four times larger method; a scan of
// the body per local grows it with the instruction count.
const double AllowedGrowth = 2.0;
const int Samples = 3;

var directory = At("artifacts/AddressOnlyLocalScaling");
var source = Path.Combine(directory, "Assembly");
Directory.CreateDirectory(source);
File.WriteAllText(Path.Combine(source, "Locals.csproj"), """
<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net11.0</TargetFramework>
<Optimize>true</Optimize></PropertyGroup></Project>
""");
// Two span fields require address-only use. Each timed holder is built in place.
static string Sum(int count)
{
    var body = new StringBuilder($"public static int Sum{count}(byte[] digits) {{ ");
    for (var index = 0; index < count; index++) body.Append($"var h{index} = new Holder(digits); ");
    body.Append("int total = 0; ");
    for (var index = 0; index < count; index++) body.Append($"total += h{index}.First(); ");
    return body.Append("return total; }").ToString();
}
File.WriteAllText(Path.Combine(source, "Locals.cs"), $$"""
public readonly ref struct Holder
{
    public readonly System.ReadOnlySpan<byte> Digits;
    public readonly System.ReadOnlySpan<byte> Other;

    public Holder(System.ReadOnlySpan<byte> digits)
    {
        Digits = digits;
        Other = digits;
    }

    public byte First() => Digits[0];
}

public readonly ref struct Cursor
{
    public readonly System.ReadOnlySpan<byte> Digits;
    public readonly int Tag;
}

[System.Runtime.CompilerServices.InlineArray(2)]
public ref struct Repeated
{
    public System.ReadOnlySpan<byte> Element;
}

public static class Locals
{
    {{Sum(SmallLocals)}}
    {{Sum(LargeLocals)}}

    public static byte Copy(byte[] digits)
    {
        var holder = new Holder(digits);
        var copy = holder;
        return copy.First();
    }

    public static byte ReadParameter(Holder value) => value.First();

    public static int ReadTag(Cursor value) => value.Tag;

    public static System.ReadOnlySpan<byte> ReadDigits(Cursor value) => value.Digits;

    public static int ReadTagByReference(in Cursor value) => value.Tag;

    public static int IgnoreRepeated(Repeated value) => 0;
}
""");
Run(["dotnet", "build", Path.Combine(source, "Locals.csproj"), "-c", "Release"]);
var assembly = Path.Combine(source, "bin/Locals.dll");

const BindingFlags internalStatic = BindingFlags.Static | BindingFlags.NonPublic;
var extractor = Assembly.LoadFrom(ExtractorPath);
var validation = extractor.GetType("Nethermind.LeanCIL.MetadataValidation", true)!;
var validate = validation.GetMethod("Validate", internalStatic)!;
var blockedType = validation.GetNestedType("Blocked", BindingFlags.NonPublic)!;
var scalar = extractor.GetType("Nethermind.LeanCIL.FeatureProfile", true)!
    .GetProperty("Scalar", internalStatic)!.GetValue(null)!;
var enumScope = extractor.GetType("Nethermind.LeanCIL.EnumTypes", true)!.GetMethod("BeginScope", internalStatic)!;
using var pinned = new PinnedMetadata(extractor, assembly);

// Validates the entry and returns the elapsed time with the reasons it was blocked.
(TimeSpan Elapsed, string[] Blocked) Validate(string entry)
{
    var blocked = (IList)Activator.CreateInstance(typeof(List<>).MakeGenericType(blockedType))!;
    using var scope = (IDisposable)enumScope.Invoke(null, null)!;
    GC.Collect();
    GC.WaitForPendingFinalizers();
    var timer = Stopwatch.StartNew();
    validate.Invoke(null, [pinned.Module, "Locals", entry, scalar, null, blocked, null, null, null, null, null, null]);
    timer.Stop();
    return (timer.Elapsed, blocked.Cast<object>()
        .Select(item => ((Exception)blockedType.GetProperty("Error")!.GetValue(item)!).Message).ToArray());
}

// A copied holder is still refused, so the timed methods are admitted because they only address theirs.
var copied = Validate("Locals::Copy(System.Byte[])").Blocked;
if (!copied.Contains("Structs with span fields are admitted only by address: Holder"))
    throw new InvalidOperationException("A copied span holder local was admitted:\n" + string.Join('\n', copied));
Console.WriteLine("PASS a holder with two span fields cannot be copied by value");

var parameter = Validate("Locals::ReadParameter(Holder)").Blocked;
if (!parameter.Any(message => message.StartsWith(
        "Unsupported by-value struct with span fields: Holder\n", StringComparison.Ordinal)))
{
    throw new InvalidOperationException("A two-span parameter was admitted:\n" + string.Join('\n', parameter));
}
Console.WriteLine("PASS a holder with two span fields cannot be passed by value");

// A direct read compiles to ldarg and ldfld, whose receiver is the holder's value rather than its address.
foreach (var (entry, refusal) in new[]
{
    ("ReadTag(Cursor)", "Unsupported by-value field read of a struct with span fields: System.Int32 Cursor::Tag\n"),
    ("ReadDigits(Cursor)", "Unsupported by-value field read of a struct with span fields: " +
        "System.ReadOnlySpan`1<System.Byte> Cursor::Digits\n"),
    ("IgnoreRepeated(Repeated)", "Unsupported inline array of spans: Repeated")
})
{
    var reasons = Validate("Locals::" + entry).Blocked;
    if (!reasons.Any(message => message.StartsWith(refusal, StringComparison.Ordinal)))
    {
        throw new InvalidOperationException($"{entry} was admitted or misreported:\n" + string.Join('\n', reasons));
    }
    Console.WriteLine("PASS refused span holder use: " + entry);
}
var byReference = Validate("Locals::ReadTagByReference(Cursor&)").Blocked;
if (byReference.Length != 0)
{
    throw new InvalidOperationException("A read through a reference was refused:\n" + string.Join('\n', byReference));
}
Console.WriteLine("PASS a holder's field is read through a reference");

// Every local of the timed methods is admitted, so no rejection path is timed.
TimeSpan Admit(int count)
{
    var method = pinned.Module.GetType("Locals").Methods.Single(candidate => candidate.Name == "Sum" + count);
    if (method.Body.Variables.Count < count)
        throw new InvalidOperationException($"Sum{count} keeps {method.Body.Variables.Count} locals, not {count}.");
    var (elapsed, blocked) = Validate($"Locals::Sum{count}(System.Byte[])");
    if (blocked.Length != 0)
        throw new InvalidOperationException($"Sum{count} must be admitted:\n" + string.Join('\n', blocked));
    return elapsed;
}

Admit(SmallLocals);
Admit(LargeLocals);
var slow = 0;
for (var sample = 0; sample < Samples; sample++)
{
    var small = Admit(SmallLocals).TotalNanoseconds / SmallLocals;
    var large = Admit(LargeLocals).TotalNanoseconds / LargeLocals;
    Console.WriteLine($"{SmallLocals} locals: {small:F0} ns/local; {LargeLocals} locals: {large:F0} ns/local");
    if (large > AllowedGrowth * small) slow++;
}
if (slow >= 2)
    throw new InvalidOperationException(
        $"Admission time per address-only local grew more than {AllowedGrowth}x in {slow}/{Samples} samples.");
Console.WriteLine("PASS address-only locals are admitted in time linear in the method's size");
