using System.Text.Json.Nodes;

partial class Program
{
    /// <summary>
    /// Recomputes the interface digest of a contract sidecar after a test edits it, as the extractor pins it, and
    /// stamps it on the sidecar and each of its certifications.
    /// </summary>
    /// <returns>The new interface digest.</returns>
    static string Redigest(JsonObject contract)
    {
        JsonObject descriptor = [];
        foreach (string field in new[] { "schema", "semanticsVersion", "formatVersion", "frameworkKey", "assemblyIdentity",
            "targetFramework", "interfaceModules", "exports", "dependencies" })
            descriptor[field] = contract[field]!.DeepClone();
        string digest = ContentKey(descriptor.ToJsonString());
        contract["interfaceDigest"] = digest;
        foreach (JsonNode? certification in contract["certifications"]!.AsArray())
            certification!["interfaceDigest"] = digest;
        return digest;
    }
}
