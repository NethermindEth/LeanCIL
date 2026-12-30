using System.Text.RegularExpressions;

partial class Program
{
    [GeneratedRegex(@"\bBuilt (?=(?<module>\S+))")]
    private static partial Regex BuiltModuleName { get; }

    static IEnumerable<string> BuiltModules(string output) =>
        BuiltModuleName.Matches(output).Select(match => match.Groups["module"].Value);

    static bool BuiltModule(string output, string module) =>
        BuiltModules(output).Contains(module, StringComparer.Ordinal);
}
