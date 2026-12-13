#!/usr/bin/env dotnet
#:property PublishAot=false

// Compares the host's ZIP1, ZIP2 and Vector64 halves of a 128-bit vector with the Lean model on
// seeded random lanes. It needs only Lean and CIL.SIMD.Intrinsics, so an ARM64 runner can run it alone.
using System.Diagnostics;
using System.Runtime.CompilerServices;
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.Arm;

const int Cases = 16;
const int Seed = 20261213;
if (!File.Exists("lakefile.toml")) throw new InvalidOperationException("Run from the LeanCIL repository root");
if (!AdvSimd.Arm64.IsSupported) throw new InvalidOperationException("The comparison needs an ARM64 AdvSimd host");

var random = new Random(Seed);
ulong Word()
{
    var bytes = new byte[sizeof(ulong)];
    random.NextBytes(bytes);
    return BitConverter.ToUInt64(bytes);
}
string Vector(Vector128<ulong> value) =>
    $"(pack128 0x{value.GetElement(0):X16} 0x{value.GetElement(1):X16})";

var claims = new List<string>();
for (var index = 0; index < Cases; index++)
{
    Vector128<ulong> left = Vector128.Create(Word(), Word()), right = Vector128.Create(Word(), Word());
    claims.Add($"zipLow64 {Vector(left)} {Vector(right)} =\n      {Vector(AdvSimd.Arm64.ZipLow(left, right))}");
    claims.Add($"zipHigh64 {Vector(left)} {Vector(right)} =\n      {Vector(AdvSimd.Arm64.ZipHigh(left, right))}");
    claims.Add($"evalIntrinsic (.vector .lower64) [.v128 {Vector(left)}] =\n      " +
        $"some (.i64 0x{left.GetLower().ToScalar():X16})");
    var halves = Vector128.Create(right.GetLower(), left.GetLower());
    claims.Add($"evalIntrinsic (.vector (.create64 128)) [.i64 0x{right.GetElement(0):X16}, " +
        $".i64 0x{left.GetElement(0):X16}] =\n      some (.v128 {Vector(halves)})");
    // Only the low lane of ToVector128Unsafe is defined, so only it is compared.
    var word = Word();
    var widened = Vector64.Create(word).ToVector128Unsafe();
    claims.Add($"evalIntrinsic (.vector (.extract64 128)) [.v128Low64 0x{word:X16}, .i32 0] =\n      " +
        $"some (.i64 0x{widened.GetElement(0):X16})");
    // A Vector64 transfer moves the eight bytes of its word, in memory order.
    var bytes = new byte[sizeof(ulong)];
    random.NextBytes(bytes);
    var loaded = Vector64.LoadUnsafe(ref Unsafe.As<byte, ulong>(ref bytes[0])).ToScalar();
    if (loaded != BitConverter.ToUInt64(bytes) || !BitConverter.IsLittleEndian)
        throw new InvalidOperationException("The host Vector64 load disagrees with the little-endian word");
    var stored = new ulong[1];
    Vector64.Create(loaded).StoreUnsafe(ref stored[0]);
    if (stored[0] != loaded) throw new InvalidOperationException("The host Vector64 store disagrees with its word");
}

var output = Path.Combine("artifacts", "AdvSimdHardware");
Directory.CreateDirectory(output);
var proof = Path.Combine(output, "AdvSimdHardware.lean");
File.WriteAllText(proof, $$"""
    import CIL.SIMD.Intrinsics
    open CIL CIL.Vector
    /-- The host CPU's ZIP1, ZIP2 and Vector64 halves on {{Cases}} seeded random vectors. -/
    theorem hostAdvSimd :
        {{string.Join(" ∧\n    ", claims)}} :=
      ⟨{{string.Join(", ", claims.Select(_ => "by decide +kernel"))}}⟩
    #print axioms hostAdvSimd

    """);

void Run(params string[] command)
{
    var start = new ProcessStartInfo(command[0]) { UseShellExecute = false };
    foreach (var argument in command[1..]) start.ArgumentList.Add(argument);
    using var process = Process.Start(start)!;
    process.WaitForExit();
    if (process.ExitCode != 0)
        throw new InvalidOperationException($"Command failed ({process.ExitCode}): {string.Join(' ', command)}");
}
Run("lake", "build", "CIL.SIMD.Intrinsics");
Run("lake", "env", "lean", proof);
Console.WriteLine($"PASS ARM64 ZIP1, ZIP2 and Vector64 halves match the Lean model on {Cases} seeded random vectors");
