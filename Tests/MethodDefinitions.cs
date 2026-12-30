using System.Text.RegularExpressions;
using Nethermind.LeanCIL;

partial class Program
{
    [GeneratedRegex(@"(?m)^def (?<name>\S+) : [^\r\n]+\r?$")]
    private static partial Regex DefinitionLine { get; }

    static Match UniqueDefinition(string source, string name)
    {
        var matches = DefinitionLine.Matches(source).Where(match => match.Groups["name"].Value == name).ToArray();
        if (matches.Length != 1) throw new InvalidOperationException("Missing unique definition: " + name);
        return matches[0];
    }

    [GeneratedRegex(@"(?m)^def method(\d+)Signature : String := (""(?:\\.|[^""\\])+"")")]
    private static partial Regex MethodSignatureLine { get; }

    static IEnumerable<(int Index, string Signature)> MethodSignatures(string source) =>
        MethodSignatureLine.Matches(source).Select(match =>
            (int.Parse(match.Groups[1].Value), IdentityText.ReadLiteral(match.Groups[2].Value)));
}
