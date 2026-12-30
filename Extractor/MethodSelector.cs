using System.Text.RegularExpressions;
using Mono.Cecil;

namespace Nethermind.LeanCIL;

internal static partial class MethodSelector
{
    static readonly Dictionary<string, string> Aliases = new(StringComparer.Ordinal)
    {
        ["bool"] = "System.Boolean", ["byte"] = "System.Byte", ["sbyte"] = "System.SByte",
        ["short"] = "System.Int16", ["ushort"] = "System.UInt16", ["int"] = "System.Int32",
        ["uint"] = "System.UInt32", ["long"] = "System.Int64", ["ulong"] = "System.UInt64",
        ["nint"] = "System.IntPtr", ["nuint"] = "System.UIntPtr", ["char"] = "System.Char",
        ["float"] = "System.Single", ["double"] = "System.Double", ["decimal"] = "System.Decimal",
        ["string"] = "System.String", ["object"] = "System.Object", ["void"] = "System.Void"
    };

    [GeneratedRegex(@"[A-Za-z_][A-Za-z0-9_.`/]*")]
    private static partial Regex TypeName { get; }

    [GeneratedRegex(@"`[0-9]+(?=\s*<)")]
    private static partial Regex GenericArity { get; }

    [GeneratedRegex(@"\s+")]
    private static partial Regex Whitespace { get; }

    static string NormalizeType(string type)
    {
        var normalized = TypeName.Replace(type.Trim(),
            match => Aliases.GetValueOrDefault(match.Value, match.Value));
        normalized = GenericArity.Replace(normalized, "");
        return Whitespace.Replace(normalized, "");
    }

    static string[] Parameters(string text)
    {
        if (string.IsNullOrWhiteSpace(text)) return [];

        var parts = new List<string>();
        var delimiters = new Stack<char>();
        var start = 0;

        for (var i = 0; i < text.Length; i++)
        {
            var character = text[i];
            if (character is '<' or '[' or '(') delimiters.Push(character);
            else if (character is '>' or ']' or ')')
            {
                if (!delimiters.TryPop(out var opening) ||
                    opening != (character == '>' ? '<' : character == ']' ? '[' : '('))
                    throw Rejections.Tag(Rejection.Selector, new ArgumentException("Malformed method selector: unbalanced parameter type"));
            }
            else if (character == ',' && delimiters.Count == 0)
            {
                parts.Add(text[start..i]);
                start = i + 1;
            }
        }

        parts.Add(text[start..]);
        if (delimiters.Count != 0 || parts.Any(string.IsNullOrWhiteSpace))
            throw Rejections.Tag(Rejection.Selector, new ArgumentException("Malformed method selector: invalid parameter list"));

        return parts.Select(NormalizeType).ToArray();
    }

    /// <summary>A selector's declaring type, member name, optional return type and parameter types.</summary>
    internal readonly record struct Parsed(string Type, string Method, string? Return, string[] Parameters);

    [GeneratedRegex(@"\A(?:(?<return>.+)\s+)?(?<type>[^\s:]+)\s*::\s*(?<method>[^\s():]+)\s*\((?<parameters>.*)\)\z")]
    private static partial Regex SelectorSyntax { get; }

    internal static Parsed Parse(string selector)
    {
        var syntax = SelectorSyntax.Match(selector.Trim());
        if (!syntax.Success)
            throw Rejections.Tag(Rejection.Selector, new ArgumentException("Malformed method selector. Use [return-type ]Type::Method(parameter-types)"));
        return new(syntax.Groups["type"].Value, syntax.Groups["method"].Value,
            syntax.Groups["return"].Success ? NormalizeType(syntax.Groups["return"].Value) : null,
            Parameters(syntax.Groups["parameters"].Value));
    }

    /// <summary>Whether a method reference is the one a parsed selector names by its declaring type's name.</summary>
    internal static bool Matches(MethodReference reference, Parsed selector) =>
        reference.DeclaringType.FullName == selector.Type && reference.Name == selector.Method &&
        (selector.Return is null || NormalizeType(reference.ReturnType.FullName) == selector.Return) &&
        reference.Parameters.Select(parameter => NormalizeType(parameter.ParameterType.FullName))
            .SequenceEqual(selector.Parameters);

    internal static MethodDefinition Resolve(ModuleDefinition module, string selector) =>
        ResolveOrNull(module, selector) ?? throw Rejections.Tag(Rejection.Selector,
            new InvalidDataException($"No method matches selector '{selector}'"));

    /// <summary>Returns null for an absent method. An ambiguous or malformed selector still fails.</summary>
    internal static MethodDefinition? ResolveOrNull(ModuleDefinition module, string selector)
    {
        var (declaringType, methodName, returnType, parameters) = Parse(selector);

        // Resolve before checking supported metadata: unsupported candidates must not
        // disappear from an ambiguous selection. Matching does not grant runtime support.
        var matches = module.GetTypes()
            .Where(type => type.FullName == declaringType || type.Name == declaringType)
            .SelectMany(type => type.Methods)
            .Where(method => method.Name == methodName &&
                (returnType is null || NormalizeType(method.ReturnType.FullName) == returnType) &&
                method.Parameters.Select(parameter => NormalizeType(parameter.ParameterType.FullName)).SequenceEqual(parameters))
            .ToArray();

        return matches.Length switch
        {
            1 => matches[0],
            0 => null,
            _ => throw Rejections.Tag(Rejection.Selector, new InvalidDataException($"Ambiguous method selector '{selector}'. Candidates:\n" +
                string.Join("\n", matches.Select(method => "  " + method.FullName).Order(StringComparer.Ordinal))))
        };
    }
}
