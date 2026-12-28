#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/FixtureFailures.cs

// Compares the host CPU's ARM64 SHA3 instructions with the Lean model on seeded random vectors. It
// needs only Lean and CIL.SIMD.Sha3, so an ARM64 SHA3 runner can run it alone; other hosts skip it.
using System.Diagnostics;
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.Arm;

const int Cases = 16;
const int Seed = 20261209;
const int RotationLimit = 64;
const int ClaimsPerTheorem = 16;
if (!File.Exists("lakefile.toml")) throw new InvalidOperationException("Run from the LeanCIL repository root");
if (!Sha3.IsSupported)
{
    Console.WriteLine("SKIP ARM64 SHA3 hardware comparison: the host does not report Sha3.IsSupported");
    return;
}

var random = new Random(Seed);
ulong Word()
{
    var bytes = new byte[sizeof(ulong)];
    random.NextBytes(bytes);
    return BitConverter.ToUInt64(bytes);
}
Vector128<ulong> Block() => Vector128.Create(Word(), Word());
// Lane 0 is the model's low 64 bits, so the literal lists lane 1 first.
string Literal(Vector128<ulong> value) => $"(0x{value.GetElement(1):X16}{value.GetElement(0):X16} : V128)";

// XorRotateRight takes a constant count, so each count is a separate compiled call.
var rotations = new Func<Vector128<ulong>, Vector128<ulong>, Vector128<ulong>>[RotationLimit];
foreach (var count in Enumerable.Range(0, RotationLimit))
{
    var left = System.Linq.Expressions.Expression.Parameter(typeof(Vector128<ulong>));
    var right = System.Linq.Expressions.Expression.Parameter(typeof(Vector128<ulong>));
    var call = System.Linq.Expressions.Expression.Call(typeof(Sha3).GetMethod(nameof(Sha3.XorRotateRight))!,
        left, right, System.Linq.Expressions.Expression.Constant((byte)count));
    rotations[count] = System.Linq.Expressions.Expression
        .Lambda<Func<Vector128<ulong>, Vector128<ulong>, Vector128<ulong>>>(call, left, right).Compile();
}

var claims = new List<string>();
for (var index = 0; index < Cases; index++)
{
    Vector128<ulong> first = Block(), second = Block(), third = Block();
    claims.Add($"armSha3Xor {Literal(first)} {Literal(second)} {Literal(third)} =\n      " +
        Literal(Sha3.Xor(first, second, third)));
    claims.Add($"armSha3BitwiseClearXor {Literal(first)} {Literal(second)} {Literal(third)} =\n      " +
        Literal(Sha3.BitwiseClearXor(first, second, third)));
    claims.Add($"armSha3RotateLeftBy1AndXor {Literal(first)} {Literal(second)} =\n      " +
        Literal(Sha3.BitwiseRotateLeftBy1AndXor(first, second)));
}
for (var count = 0; count < RotationLimit; count++)
{
    Vector128<ulong> left = Block(), right = Block();
    claims.Add($"armSha3XorRotateRight {Literal(left)} {Literal(right)} {count} =\n      " +
        Literal(rotations[count](left, right)));
}
var output = Path.Combine("artifacts", "Sha3Hardware");
Directory.CreateDirectory(output);
var proof = Path.Combine(output, "Sha3Hardware.lean");
// One conjunction of every claim exceeds instance synthesis limits, so each theorem takes a chunk.
var theorems = claims.Chunk(ClaimsPerTheorem).Select((chunk, index) => $$"""
    /-- Chunk {{index}} of the host CPU's EOR3, BCAX and RAX1 on {{Cases}} seeded random vector
        triples, and XAR at every rotation from 0 to {{RotationLimit - 1}}. -/
    theorem hostSha3_{{index}} :
        {{string.Join(" ∧\n    ", chunk)}} := by
      decide +kernel
    #print axioms hostSha3_{{index}}
    """);
File.WriteAllText(proof, $"import CIL.SIMD.Sha3\nopen CIL CIL.Vector\n{string.Join("\n", theorems)}\n");

void Run(params string[] command)
{
    var start = new ProcessStartInfo(command[0]) { UseShellExecute = false };
    foreach (var argument in command[1..]) start.ArgumentList.Add(argument);
    using var process = Process.Start(start)!;
    process.WaitForExit();
    if (process.ExitCode != 0)
        throw new InvalidOperationException($"Command failed ({process.ExitCode}): {string.Join(' ', command)}");
}
Run("lake", "build", "CIL.SIMD.Sha3");
Run("lake", "env", "lean", proof);
Console.WriteLine($"PASS ARM64 EOR3, BCAX, RAX1 and XAR match the Lean SHA3 model on {Cases + RotationLimit} cases");
