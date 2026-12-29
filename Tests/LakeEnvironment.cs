#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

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
}
finally { Directory.Delete(package, true); }
