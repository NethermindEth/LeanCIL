using System.Buffers;
using System.Text.Json;
using Mono.Cecil;

namespace Nethermind.LeanCIL;

/// <summary>
/// Writes `identity.json`. Every extraction and check writes one manifest, and building serializer metadata for its
/// record costs more than its text, so its properties are written one by one.
/// </summary>
internal static class ManifestJson
{
    /// <summary>The indented UTF-8 object whose properties <paramref name="write"/> writes.</summary>
    internal static byte[] Object(Action<Utf8JsonWriter> write)
    {
        var buffer = new ArrayBufferWriter<byte>();
        using (var json = new Utf8JsonWriter(buffer, new JsonWriterOptions { Indented = true }))
        {
            json.WriteStartObject();
            write(json);
            json.WriteEndObject();
        }
        return buffer.WrittenSpan.ToArray();
    }

    /// <summary>An array property that holds the value <paramref name="write"/> writes for each item.</summary>
    internal static void WriteArray<T>(this Utf8JsonWriter json, string name, IEnumerable<T> items, Action<T> write)
    {
        json.WriteStartArray(name);
        foreach (var item in items) write(item);
        json.WriteEndArray();
    }

    internal static void WriteStrings(this Utf8JsonWriter json, string name, IEnumerable<string> values) =>
        json.WriteArray(name, values, json.WriteStringValue);

    /// <summary>An array property of objects whose properties <paramref name="write"/> writes.</summary>
    internal static void WriteObjects<T>(this Utf8JsonWriter json, string name, IEnumerable<T> items,
        Action<T> write) => json.WriteArray(name, items, item =>
    {
        json.WriteStartObject();
        write(item);
        json.WriteEndObject();
    });

    /// <summary>The profile as the serializer writes it, which is how a check reads it back.</summary>
    internal static void WriteProfile(this Utf8JsonWriter json, string name, FeatureProfile profile)
    {
        json.WriteStartObject(name);
        json.WriteString(nameof(FeatureProfile.Name), profile.Name);
        json.WriteString(nameof(FeatureProfile.Architecture), profile.Architecture);
        json.WriteNumber(nameof(FeatureProfile.NativeWidth), profile.NativeWidth);
        json.WriteBoolean(nameof(FeatureProfile.LittleEndian), profile.LittleEndian);
        foreach (var feature in Enum.GetValues<Feature>()) json.WriteBoolean(feature.ToString(), profile.Get(feature));
        json.WriteEndObject();
    }

    // Where each body sits in the image is recorded here, outside the Lean evidence, for the strict audit.
    // A method's assembly is its pin index: 0 the selected assembly, k its k-th reference.
    internal static void WriteMethod(this Utf8JsonWriter json, MethodDefinition method, PinnedAssemblies pinned)
    {
        json.WriteString("signature", method.FullName);
        json.WriteNumber("assembly", pinned.Index(method.Module));
        json.WriteNumber("token", method.MetadataToken.ToInt32());
        json.WriteNumber("bodyAddress",
            ((MethodDefinition)pinned.Original(method.Module).LookupToken(method.MetadataToken)).RVA);
        if (MethodSpecialization.Source(method) is { } origin)
        {
            json.WriteStartObject("specialization");
            json.WriteString(nameof(origin.Definition), origin.Definition);
            json.WriteStrings(nameof(origin.TypeArguments), origin.TypeArguments);
            json.WriteEndObject();
        }
        else json.WriteNull("specialization");
        json.WriteStrings("locals", method.Body.Variables.Select(local => local.VariableType.FullName));
        json.WriteStrings("instructions", method.Body.Instructions.Select(instruction => instruction.ToString()));
    }

    internal static void WriteLayout(this Utf8JsonWriter json, TypeDefinition type)
    {
        json.WriteString("name", type.FullName);
        json.WriteNumber("size", type.ClassSize);
        json.WriteObjects("fields", type.Fields.Where(field => !field.IsStatic), field =>
        {
            json.WriteString("name", field.Name);
            json.WriteNumber("offset", field.Offset);
            json.WriteString("type", field.FieldType.FullName);
        });
    }
}
