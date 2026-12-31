#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Security.Cryptography;
using System.Text.Json;

var root = Path.Combine(Path.GetTempPath(), "leancil-file-hashing-" + Guid.NewGuid().ToString("N"));
Directory.CreateDirectory(root);
try
{
    var files = new List<(string Name, string Path)>();
    foreach (var size in new[] { 0, 1, 4096, 65535, 65536, 65537, 1048576 })
    {
        var path = Path.Combine(root, size + ".bin");
        var bytes = new byte[size];
        new Random(size).NextBytes(bytes);
        File.WriteAllBytes(path, bytes);
        files.Add((size + ".bin", path));
    }
    var expected = new SortedDictionary<string, string>(StringComparer.Ordinal);
    foreach (var (name, path) in files)
        expected.Add(name, Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path))));
    foreach (var entries in new[] { files.ToArray(), files.AsEnumerable().Reverse().ToArray() })
        if (JsonSerializer.Serialize(HashFiles(entries)) != JsonSerializer.Serialize(expected))
            throw new InvalidOperationException("Parallel hashing changed the manifest bytes.");
    if (HashFiles([]).Count != 0) throw new InvalidOperationException("Empty manifest changed.");

    File.WriteAllText(Path.Combine(root, "cache-manifest.json"), "excluded");
    File.WriteAllText(Path.Combine(root, "cache-receipt.hmac"), "excluded");
    if (!Same(expected, CacheFiles(root))) throw new InvalidOperationException("Cache file selection changed.");
    File.WriteAllText(files[0].Path, "changed");
    if (Same(expected, CacheFiles(root))) throw new InvalidOperationException("A later scan missed a changed file.");

    try
    {
        HashFiles([files[1], ("missing-a", Path.Combine(root, "missing-a")),
            .. Enumerable.Range(0, 200).Select(index => ("missing-" + index, Path.Combine(root, "missing-" + index)))]);
        throw new InvalidOperationException("Missing files were accepted.");
    }
    catch (FileNotFoundException error)
    {
        if (Path.GetFileName(error.FileName) != "missing-a")
            throw new InvalidOperationException("The failure of a later file was reported: " + error.FileName);
    }
    try
    {
        HashFiles([files[0], files[0]]);
        throw new InvalidOperationException("Duplicate manifest keys were accepted.");
    }
    catch (ArgumentException) { }
    Console.WriteLine("PASS parallel file hashes, deterministic manifests, fresh scans and failures");

    CheckWorkers();
}
finally { Directory.Delete(root, recursive: true); }

// Every file is attempted even when an earlier one fails, by at most one thread per processor.
static void CheckWorkers()
{
    ThreadPool.GetMinThreads(out var workerThreads, out var completionThreads);
    var count = Environment.ProcessorCount * 8;
    // Without idle threads the pool itself would hide a missing bound.
    ThreadPool.SetMinThreads(Math.Max(workerThreads, Environment.ProcessorCount * 4), completionThreads);
    int running = 0, most = 0, attempted = 0;
    try
    {
        ForEachFile(count, index =>
        {
            var now = Interlocked.Increment(ref running);
            int seen;
            while ((seen = Volatile.Read(ref most)) < now) Interlocked.CompareExchange(ref most, now, seen);
            Thread.Sleep(20);
            Interlocked.Increment(ref attempted);
            Interlocked.Decrement(ref running);
            if (index % 2 == 1) throw new IOException("file " + index);
        });
        throw new InvalidOperationException("Failed files were accepted.");
    }
    catch (IOException error) when (error.Message == "file 1") { }
    finally { ThreadPool.SetMinThreads(workerThreads, completionThreads); }
    if (attempted != count) throw new InvalidOperationException($"Only {attempted} of {count} files were attempted.");
    if (most > Environment.ProcessorCount)
        throw new InvalidOperationException(
            $"{most} files were read at once on {Environment.ProcessorCount} processors.");
    Console.WriteLine("PASS file workers are bounded, attempt every file and report the first failure");
}
