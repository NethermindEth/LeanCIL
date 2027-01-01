#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Text.Json;

// Windows holds at most 32,767 characters in one variable, so the padding is spread over several.
const int PaddingVariables = 8;
const int PaddingCharacters = 8192;

var package = At("artifacts/LakeEnvironment-" + Guid.NewGuid().ToString("N"));
Directory.CreateDirectory(Path.Combine(package, "Probe"));
File.WriteAllText(Path.Combine(package, "lakefile.toml"), "name = \"envprobe\"\n[[lean_lib]]\nname = \"Probe\"\n");
File.WriteAllText(Path.Combine(package, "Probe", "Imported.lean"), "def imported : Nat := 1\n");
File.WriteAllText(Path.Combine(package, "Probe.lean"),
    "import Probe.Imported\ntheorem imported_value : imported = 1 := rfl\n");
File.Copy(At("lean-toolchain"), Path.Combine(package, "lean-toolchain"));
try
{
    Console.WriteLine("Building a module that imports another under an environment larger than 64 KiB");
    var padding = Enumerable.Range(0, PaddingVariables).ToDictionary(
        index => "LEANCIL_ENVIRONMENT_PADDING_" + index, _ => new string('x', PaddingCharacters));
    // The import resolves only when Lake's LEAN_PATH reaches the Lean process it starts.
    Run(["lake", "build", "Probe"], package, environment: padding);
    if (!File.Exists(Path.Combine(package, ".lake", "build", "lib", "lean", "Probe.olean")))
        throw new InvalidOperationException("Lake reported success without building the importing module.");
    CheckCheckoutManifest(package);
}
finally { Directory.Delete(package, true); }

static void CheckCheckoutManifest(string library)
{
    var directory = Path.Combine(library, ".lake", "leancil-checkout");
    var manifest = Path.Combine(directory, "lake-manifest.json");
    void Configure()
    {
        WriteCheckoutConfiguration(directory, library);
        using var published = JsonDocument.Parse(File.ReadAllBytes(manifest));
        if (published.RootElement.GetProperty("packages").GetArrayLength() != 1)
            throw new Exception("A checkout reader saw an incomplete manifest.");
    }
    Concurrently(Configure, Configure, Configure, Configure);
    File.WriteAllText(manifest, "");
    Configure();
    using var expected = JsonDocument.Parse(File.ReadAllBytes(manifest));
    File.SetLastWriteTimeUtc(manifest, DateTime.UtcNow.AddDays(-1));
    var stamp = File.GetLastWriteTimeUtc(manifest);
    void Read()
    {
        Configure();
        if (!ConsumerSourceDirectories(directory, []).Any(path =>
                LocationComparer.Equals(ResolvedPath(path), ResolvedPath(library))))
            throw new Exception("Lake did not resolve the local framework.");
    }
    Concurrently(Read, Read);
    if (File.GetLastWriteTimeUtc(manifest) != stamp)
        throw new Exception("Reading the checkout rewrote its manifest.");
    Run(["lake", "update"], directory);
    using var generated = JsonDocument.Parse(File.ReadAllBytes(manifest));
    if (!JsonElement.DeepEquals(expected.RootElement, generated.RootElement))
        throw new Exception("The checkout manifest differs from Lake's.\n" + generated.RootElement);
    Console.WriteLine("PASS concurrent checkout readers use the complete local Lake manifest");
}
