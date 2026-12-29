using System.Text;
using System.Text.RegularExpressions;

/// <summary>Lean source shared by the declaration and operation checks in CI.</summary>
internal static partial class LeanSource
{
    // Ignore declarations and constructor names in comments and strings. Keep line boundaries.
    internal static string Code(string source)
    {
        var text = new StringBuilder();
        int depth = 0;
        for (int index = 0; index < source.Length; index++)
        {
            var rest = source.AsSpan(index);
            if (rest.StartsWith("/-"))
            {
                depth++;
                index++;
                text.Append(' ');
            }
            else if (depth > 0 && rest.StartsWith("-/"))
            {
                depth--;
                index++;
            }
            else if (source[index] == '\n') text.Append('\n');
            else if (depth > 0) continue;
            else if (rest.StartsWith("--"))
            {
                var end = source.IndexOf('\n', index);
                if (end < 0) break;
                index = end - 1;
            }
            else if (rest.StartsWith("'\"'"))
            {
                index += 2;
                text.Append(' ');
            }
            else if (source[index] == '"')
            {
                // A syntax declaration can put an unquoted parameter after a string.
                text.Append("\"\"");
                while (++index < source.Length && source[index] != '"')
                {
                    if (source[index] == '\\' && index + 1 < source.Length) index++;
                    if (source[index] == '\n') text.Append('\n');
                }
            }
            else text.Append(source[index]);
        }
        return text.ToString();
    }

    [GeneratedRegex(@"(?m)^[ \t]*(?:@\[[^\]\n]*\]\s*)?(?:(?:private|protected|public)\s+)*" +
        @"inductive\s+(?<type>[\w'!?]+)(?<body>[\s\S]*?)(?=^[^\s|]|\z)")]
    private static partial Regex Inductive { get; }

    [GeneratedRegex(@"\|\s*(?<name>[\w'!?]+)")]
    private static partial Regex Constructor { get; }

    /// <summary>Constructors of the top-level operation types in a Lean source file.</summary>
    internal static Dictionary<string, string[]> Operations(string source)
    {
        Dictionary<string, string[]> cases = new(StringComparer.Ordinal);
        foreach (Match match in Inductive.Matches(Code(source)))
        {
            var type = match.Groups["type"].Value;
            var body = match.Groups["body"].Value;
            var names = Constructor.Matches(body).Select(item => item.Groups["name"].Value).ToArray();
            if (!body.TrimStart().StartsWith("where", StringComparison.Ordinal) || names.Length == 0)
                throw new InvalidDataException($"Cannot read the constructors of {type} for operation coverage.");
            cases.Add(type, names);
        }
        return cases;
    }
}
