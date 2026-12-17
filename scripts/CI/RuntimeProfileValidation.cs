using System.Reflection;
using System.Text;
using System.Text.Json;
using System.Text.Json.Nodes;

internal static class RuntimeProfileValidation
{
    // Observation fields for getters that extraction answers with their base class's capability.
    internal static readonly (string Nested, string Base, string Getter, string BaseGetter)[] NestedGetters =
    [
        ("advSimd64", "advSimd", "AdvSimd.Arm64", "AdvSimd"),
        ("avx512VbmiVL", "avx512Vbmi", "Avx512Vbmi.VL", "Avx512Vbmi"),
        ("aesX64", "aes", "Aes.X64", "Aes"),
        ("armAes64", "armAes", "Aes.Arm64", "Arm Aes"),
        ("armSha364", "armSha3", "Sha3.Arm64", "Sha3")
    ];

    internal static IEnumerable<(string Json, bool Valid)> Observations(IEnumerable<string> files)
    {
        foreach (var file in files)
        {
            var observations = JsonNode.Parse(File.ReadAllText(file))!.AsArray();
            if (observations.Count == 0) throw new InvalidDataException("Empty runtime evidence: " + file);
            foreach (var observation in observations)
            {
                var profile = observation!["observed"]!.DeepClone().AsObject();
                // A missing measurement would deserialize as false even on a Vector512-capable host.
                if (profile["vector512Accelerated"]?.GetValueKind() is not (JsonValueKind.True or JsonValueKind.False))
                    throw new InvalidDataException($"vector512Accelerated must be a Boolean: {file}");
                // Feature getters read each nested class as its base; a split observation refutes that model.
                foreach (var (nested, baseFlag, getter, baseGetter) in NestedGetters)
                {
                    if (profile[nested]?.GetValue<bool>() is not bool value ||
                        value != profile[baseFlag]?.GetValue<bool>())
                        throw new InvalidDataException($"{getter} is missing or differs from {baseGetter}: {file}");
                    profile.Remove(nested);
                }
                profile.Remove("runtime");
                profile.Remove("runtimeVersion");
                profile.Remove("os");
                profile["name"] = Path.GetFileName(file) + ":" + observation["configuration"]!.GetValue<string>();
                profile["architecture"] = profile["architecture"]!.GetValue<string>().ToLowerInvariant();
                profile["nativeWidth"] = 64;
                profile["littleEndian"] = true;
                yield return (profile.ToJsonString(), true);
            }
        }
    }

    // The same cases exercise the production C# validator and kernel-checked Lean policy.
    internal static void Check(IEnumerable<(string Json, bool Valid)> cases, string extractor, string leanFile)
    {
        var type = Assembly.LoadFrom(Path.GetFullPath(extractor)).GetType("Nethermind.LeanCIL.FeatureProfile", true)!;
        var validate = type.GetMethod("Validate", BindingFlags.Instance | BindingFlags.NonPublic)!;
        var lean = type.GetProperty("Lean", BindingFlags.Instance | BindingFlags.NonPublic)!;
        var options = new JsonSerializerOptions { PropertyNameCaseInsensitive = true };
        var source = new StringBuilder("import CIL.Features\nnamespace RuntimeProfileEvidence\n");
        var index = 0;
        foreach (var (json, valid) in cases)
        {
            var profile = JsonSerializer.Deserialize(json, type, options)!;
            var accepted = true;
            try { validate.Invoke(profile, null); }
            catch (TargetInvocationException exception) when (exception.InnerException is InvalidDataException)
            { accepted = false; }
            if (accepted != valid) throw new InvalidDataException("Unexpected runtime profile validation result: " + json);
            source.AppendLine($"def profile{index} : CIL.FeatureProfile := {lean.GetValue(profile)}");
            source.AppendLine($"theorem case{index} : {(valid ? "" : "¬ ")}profile{index}.Valid := by decide +kernel");
            source.AppendLine($"#print axioms case{index}");
            index++;
        }
        if (index == 0) throw new InvalidDataException("No runtime profile cases supplied.");
        source.AppendLine("end RuntimeProfileEvidence");
        File.WriteAllText(leanFile, source.ToString());
        Console.WriteLine($"C# accepted the expected results for {index} runtime profile cases; Lean evidence: {leanFile}");
    }
}
