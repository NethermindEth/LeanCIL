#!/usr/bin/env dotnet
#:property PublishAot=false
#:property AssemblyName=LeanCIL.GeneratedRegexes

using System.Runtime.CompilerServices;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

// A target-typed constructor can use the type on a declaration or an expression-bodied member.
static TypeSyntax? TargetType(ImplicitObjectCreationExpressionSyntax creation) => creation.Parent?.Parent switch
{
    VariableDeclaratorSyntax { Parent: VariableDeclarationSyntax declaration } => declaration.Type,
    PropertyDeclarationSyntax property => property.Type,
    MethodDeclarationSyntax method => method.ReturnType,
    _ => null
};

// Scan C# syntax so comments and source fixtures in string literals cannot report calls.
static IEnumerable<int> Violations(string source)
{
    if (!source.Contains("Regex", StringComparison.Ordinal)) yield break;
    var root = CSharpSyntaxTree.ParseText(source).GetCompilationUnitRoot();
    HashSet<string> names = ["Regex"];
    bool IsRegex(SyntaxNode type) => type is NullableTypeSyntax nullable
        ? IsRegex(nullable.ElementType) : names.Contains(type.GetLastToken().ValueText);
    foreach (var node in root.DescendantNodes())
    {
        if (node is UsingDirectiveSyntax { Alias: { } alias, Name: { } name } && IsRegex(name))
            names.Add(alias.Name.Identifier.ValueText);
        var rejected = node switch
        {
            UsingDirectiveSyntax { Name: { } imported } directive =>
                directive.StaticKeyword.IsKind(SyntaxKind.StaticKeyword) && IsRegex(imported),
            InvocationExpressionSyntax { Expression: MemberAccessExpressionSyntax call } => IsRegex(call.Expression),
            ObjectCreationExpressionSyntax creation => IsRegex(creation.Type),
            ImplicitObjectCreationExpressionSyntax creation => TargetType(creation) is { } type && IsRegex(type),
            AttributeSyntax attribute when attribute.Name.GetLastToken().ValueText is
                "GeneratedRegex" or "GeneratedRegexAttribute" =>
                attribute.Parent?.Parent is not PropertyDeclarationSyntax property ||
                !property.Modifiers.Any(SyntaxKind.StaticKeyword) ||
                !property.Modifiers.Any(SyntaxKind.PartialKeyword),
            _ => false
        };
        if (rejected) yield return node.GetLocation().GetLineSpan().StartLinePosition.Line + 1;
    }
}

static IEnumerable<string> Sources(string directory)
{
    foreach (var path in Directory.EnumerateFiles(directory, "*.cs")) yield return path;
    foreach (var child in Directory.EnumerateDirectories(directory))
    {
        if (Path.GetFileName(child) is "bin" or "obj" or "artifacts" ||
            File.GetAttributes(child).HasFlag(FileAttributes.ReparsePoint)) continue;
        foreach (var path in Sources(child)) yield return path;
    }
}

static string SourcePath([CallerFilePath] string path = "") => path;

const string rejected = """
    using Alias = System.Text.RegularExpressions.Regex;
    Regex /* call */ .IsMatch(text, pattern);
    System.Text.RegularExpressions.Regex
        .Replace(text, pattern, "");
    var instance = new Regex(pattern);
    Regex inferred = new(pattern);
    var result = $"Match {Regex.Match(text, pattern)}";
    Alias.Escape(input);
    partial class Patterns {
        [GeneratedRegex("x")] public static partial Regex Method();
        [GeneratedRegexAttribute("y")] public partial Regex Instance { get; }
        public static Regex Runtime => new("x");
    }
    """;
if (!Violations(rejected).SequenceEqual([2, 3, 5, 6, 7, 8, 10, 11, 12]))
    throw new InvalidOperationException("Missed a runtime regex or invalid generated regex declaration");
if (!Violations("using static System.Text.RegularExpressions.Regex;").Any())
    throw new InvalidOperationException("Missed a static regex import");
if (!Violations("Regex? optional = new(pattern);").Any())
    throw new InvalidOperationException("Missed a target-typed nullable regex");

const string allowed = """"
    // Regex.IsMatch(text, pattern);
    /* new Regex(text) */
    var scratch = "var calls = Regex.Matches(emitted, @\"x\");";
    var fixture = """new Regex("x")""";
    var matched = Patterns.Word.IsMatch(text);
    partial class Patterns {
        [GeneratedRegex("x")] public static partial Regex Word { get; }
    }
    """";
if (Violations(allowed).Any()) throw new InvalidOperationException("Rejected a literal or generated regex property");

var root = Path.GetFullPath(Path.Combine(Path.GetDirectoryName(SourcePath())!, ".."));
var failures = 0;
foreach (var directory in new[] { "Extractor", "scripts", "Tests" })
foreach (var path in Sources(Path.Combine(root, directory)))
foreach (var line in Violations(File.ReadAllText(path)).Distinct())
{
    var relative = Path.GetRelativePath(root, path);
    Console.Error.WriteLine($"{relative}:{line}: use a [GeneratedRegex] static partial property");
    failures++;
}
if (failures != 0) return 1;
Console.WriteLine("PASS generated regex properties in Extractor, scripts and Tests");
return 0;
