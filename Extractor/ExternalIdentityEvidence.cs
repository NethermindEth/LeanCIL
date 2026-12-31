using System.Globalization;
using System.Text;

namespace Nethermind.LeanCIL;

/// <summary>
/// External method identities stored as their UTF-8 bytes, so that no kernel comparison encodes one. Each definition
/// carries one proof that the bytes are the encoding of the quoted text.
/// </summary>
internal sealed class ExternalIdentityEvidence
{
    readonly Dictionary<string, int> indices = new(StringComparer.Ordinal);
    readonly List<string> identities = [];
    int emitted;

    internal string Reference(string identity, bool reachable)
    {
        if (!reachable) return IdentityText.Quote(identity);
        if (!indices.TryGetValue(identity, out var index))
        {
            index = identities.Count;
            identities.Add(identity);
            indices.Add(identity, index);
        }
        return "externalIdentity" + index.ToString(CultureInfo.InvariantCulture);
    }

    internal void Emit(StringBuilder lean, StringBuilder? decoderInputs = null)
    {
        while (emitted < identities.Count)
        {
            var identity = identities[emitted];
            var name = "externalIdentity" + emitted.ToString(CultureInfo.InvariantCulture);
            var bytes = ByteLiterals.Of(IdentityText.Utf8(identity));
            var spelling = IdentityText.Quote(identity);
            decoderInputs?.AppendLine($"def {name} : String := {spelling}");
            lean.AppendLine($"def {name} : String := Extraction.storedString {bytes} {spelling} (by cil_kernel_rfl)");
            emitted++;
        }
    }
}
