#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Text.Json;

if (args is ["fail-preparation", var workspace])
{
    FailPreparation(workspace);
    throw new Exception("The malformed donor was accepted.");
}
CheckFailureCleanup();

// Synthetic donor bytes exercise authentication and invalidation without running a compiler.
var root = At("artifacts/LibraryIncremental-" + Guid.NewGuid().ToString("N"));
var donor = Path.Combine(root, "donor");
Directory.CreateDirectory(donor);
using var verifier = new Program();
var current = LibrarySources(CommonInputs());
foreach (var name in current.Keys)
{
    var target = Path.Combine(donor, name);
    Directory.CreateDirectory(Path.GetDirectoryName(target)!);
    CopyLibrarySource(name, target);
}
const string changed = "CIL/Replay.lean";
File.AppendAllText(Path.Combine(donor, changed), "\n-- previous source\n");
File.WriteAllText(Path.Combine(donor, "CIL/Removed.lean"), "-- removed source\n");
string[] stale = [".lake/build/lib/lean/CIL/Replay.olean", ".lake/build/ir/CIL/Replay.c",
    ".lake/build/lib/lean/CIL/Removed.olean", ".lake/build/bin/leancil-audit",
    CertifiedFingerprintsName];
string[] retained = [".lake/build/lib/lean/CIL.olean", ".lake/build/lib/lean/CIL/Types.olean",
    ".lake/build/lib/lean/CIL/Types.trace"];
foreach (var name in stale.Concat(retained))
{
    var target = Path.Combine(donor, name);
    Directory.CreateDirectory(Path.GetDirectoryName(target)!);
    File.WriteAllText(target, "authenticated " + name);
}
string Publish()
{
    var (key, _) = verifier.LibraryIdentity(LibrarySources(CacheFiles(donor)));
    File.WriteAllText(Path.Combine(donor, "library-key.txt"), key);
    File.WriteAllText(Path.Combine(donor, "cache-manifest.json"), JsonSerializer.Serialize(CacheFiles(donor)));
    return Sha(Path.Combine(donor, "cache-manifest.json"));
}
var digest = Publish();
var destination = Path.Combine(root, "staged");
verifier.StageIncrementalLibrary(destination, donor, digest, current);
if (stale.Any(name => File.Exists(Path.Combine(destination, name))) ||
    File.Exists(Path.Combine(destination, "CIL/Removed.lean")) ||
    retained.Any(name => Sha(Path.Combine(destination, name)) != Sha(Path.Combine(donor, name))))
    throw new Exception("Incremental staging retained stale outputs or lost authenticated unaffected outputs.");
File.WriteAllText(Path.Combine(destination, retained[0]), "private mutation");
if (!File.ReadAllText(Path.Combine(donor, retained[0])).StartsWith("authenticated ", StringComparison.Ordinal))
    throw new Exception("Incremental staging shares writable bytes with donor.");
Console.WriteLine("PASS changed/deleted module invalidation, unaffected trace reuse, native/metadata reset and isolation");

// A checkout that differs only in its test libraries keeps the donor's identity and configuration.
SortedDictionary<string, string> WithLakefile(string lakefile) =>
    new(current, StringComparer.Ordinal) { ["lakefile.toml"] = ContentKey(LibraryLakefile(lakefile)) };
var checkoutLakefile = File.ReadAllText(At("lakefile.toml"));
var testLibrary = WithLakefile(checkoutLakefile + "\n[[lean_lib]]\nname = \"Tests.Added\"\n");
var packageOption = WithLakefile(checkoutLakefile + "\n[leanOptions]\nautoImplicit = false\n");
if (verifier.LibraryIdentity(testLibrary).Key != verifier.LibraryIdentity(current).Key ||
    verifier.LibraryIdentity(packageOption).Key == verifier.LibraryIdentity(current).Key)
    throw new Exception("Library identity tracks test libraries or ignores package options.");
verifier.StageIncrementalLibrary(Path.Combine(root, "test-library"), donor, digest, testLibrary);
Console.WriteLine("PASS an added test library keeps the library identity and incremental configuration");

void Reject(string label, string expected, SortedDictionary<string, string>? sources = null)
{
    try { verifier.StageIncrementalLibrary(Path.Combine(root, label), donor, digest, sources ?? current); }
    catch (InvalidDataException error) when (error.Message.Contains(expected, StringComparison.Ordinal))
    {
        Console.WriteLine("PASS incremental donor rejects " + label);
        return;
    }
    throw new Exception("Incremental donor accepted " + label);
}
var oldDigest = digest;
digest = new string('0', 64);
Reject("wrong-digest", "manifest digest mismatch");
digest = oldDigest;
File.AppendAllText(Path.Combine(donor, retained[0]), "tampered");
Reject("tampered-artifact", "identity or integrity mismatch");
_ = Publish();
Reject("self-rehashed-manifest", "manifest digest mismatch");
digest = Publish();
Reject("changed-package-option", "build configuration changed", packageOption);
File.AppendAllText(Path.Combine(donor, "lakefile.toml"), "\n[leanOptions]\nautoImplicit = false\n");
digest = Publish();
Reject("changed-configuration", "build configuration changed");
CopyLibrarySource("lakefile.toml", Path.Combine(donor, "lakefile.toml"));
digest = Publish();
File.WriteAllText(Path.Combine(donor, "library-key.txt"), "another-runtime-or-toolchain");
File.WriteAllText(Path.Combine(donor, "cache-manifest.json"), JsonSerializer.Serialize(CacheFiles(donor)));
digest = Sha(Path.Combine(donor, "cache-manifest.json"));
Reject("incompatible-toolchain", "identity or integrity mismatch");

// The fixture failure reporter exits before the entry point unwinds its using and finally blocks.
static void FailPreparation(string workspace)
{
    var supplied = Path.Combine(workspace, "supplied");
    Directory.CreateDirectory(supplied);
    try
    {
        CreateSession(supplied, []);
        throw new Exception("A session opened without a toolchain.");
    }
    catch (FileNotFoundException) { }
    if (Directory.EnumerateDirectories(Path.GetTempPath(), "leancil-session-*").Any())
        throw new Exception("A failed session setup left a partial package.");

    // Windows refuses to remove the file until the handle closes. The setup error still reaches the caller.
    FileStream? locked = null;
    try
    {
        CreateScratch("setup-", workspace, path =>
        {
            locked = File.Create(Path.Combine(path, "open"));
            throw new InvalidDataException("setup failed");
        });
    }
    catch (InvalidDataException error) when (error.Message == "setup failed") { }
    finally { locked?.Dispose(); }

    File.Copy(At("lean-toolchain"), Path.Combine(supplied, "lean-toolchain"));
    File.WriteAllText(Path.Combine(supplied, "cache-manifest.json"), "{}");
    var session = CreateSession(supplied, []);
    var batch = CreateScratch("leancil-batch-");
    var proof = CreateScratch("proof-", workspace);
    File.WriteAllText(Path.Combine(proof, "Proof.lean"), "scratch");

    var released = CreateScratch("proof-", workspace);
    DeleteScratch(released);
    Directory.CreateDirectory(released);
    File.WriteAllText(Path.Combine(released, "keep"), "reused");
    var moved = CreateScratch("leancil-library-", workspace);
    File.WriteAllText(Path.Combine(moved, "keep"), "published");
    MoveOrCopyTree(moved, Path.Combine(workspace, "published"));
    Directory.CreateDirectory(moved);
    var pending = ScratchBeside(Path.Combine(workspace, "next"));
    MoveOrCopyTree(CreateScratch("build-", workspace), pending);
    File.WriteAllLines(Path.Combine(workspace, "paths"), [session, batch, proof, pending, released, moved]);

    using var verification = new Program
    {
        freshLibrary = true, incrementalLibrary = supplied, incrementalDigest = new string('0', 64)
    };
    verification.Library(Inputs(At("CIL.lean")));
}

static void CheckFailureCleanup()
{
    var workspace = Directory.CreateTempSubdirectory("leancil-fixture-").FullName;
    try
    {
        var temp = Directory.CreateDirectory(Path.Combine(workspace, "tmp")).FullName;
        var unrelated = Path.Combine(temp, "leancil-library-" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(unrelated);
        var result = Execute(["dotnet", typeof(Program).Assembly.Location, "fail-preparation", workspace],
            environment: new Dictionary<string, string>
            {
                ["TEMP"] = temp, ["TMP"] = temp, ["TMPDIR"] = temp, ["LEANCIL_CERTIFIED_LIBRARY"] = ""
            });
        if (result.Code != 1 || !result.Stderr.Contains("Incremental donor manifest digest mismatch"))
            throw new Exception("The failed fixture lost its original diagnostic or exit code.\n" + result.Output);
        if (File.ReadAllLines(Path.Combine(workspace, "paths")) is not
            [var session, var batch, var proof, var pending, var released, var moved])
            throw new Exception("Incomplete list of fixture directories.");
        if (Directory.Exists(session) || Directory.Exists(batch) || Directory.Exists(proof) ||
            Directory.Exists(pending) || Directory.EnumerateDirectories(workspace, "setup-*").Any() ||
            !Directory.EnumerateDirectories(temp, "leancil-library-*").SequenceEqual([unrelated]))
            throw new Exception("The failed fixture left private scratch or removed another run's directory.");
        if (File.ReadAllText(Path.Combine(released, "keep")) != "reused" || !Directory.Exists(moved) ||
            File.ReadAllText(Path.Combine(workspace, "published", "keep")) != "published" ||
            File.ReadAllText(Path.Combine(workspace, "supplied", "cache-manifest.json")) != "{}")
            throw new Exception("The failed fixture changed a released, published or supplied directory.");
        Console.WriteLine("PASS a failed fixture removes only its own working directories");
    }
    finally { Directory.Delete(workspace, recursive: true); }
}
