using System.Collections.Immutable;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Diagnostics;
using Microsoft.CodeAnalysis.Operations;

namespace Nethermind.LeanCIL.SourceDiagnostics;

/// <summary>Reports C# constructs likely to produce unsupported CIL in explicitly selected methods.</summary>
[DiagnosticAnalyzer(LanguageNames.CSharp)]
public sealed class SourceDiagnosticsAnalyzer : DiagnosticAnalyzer
{
    const string TargetsFile = "LeanCIL.methods.txt";
    const string Category = "LeanCIL";

    static readonly DiagnosticDescriptor Boxing = new("LCIL0001", "Boxing conversion",
        "This conversion may emit the unsupported CIL 'box' instruction. Keep the value in its concrete type",
        Category, DiagnosticSeverity.Warning, isEnabledByDefault: true);

    static readonly DiagnosticDescriptor Capture = new("LCIL0002", "Capturing lambda",
        "This lambda may generate unsupported closure code. Use a static lambda and pass captured state explicitly",
        Category, DiagnosticSeverity.Warning, isEnabledByDefault: true);

    static readonly DiagnosticDescriptor Filter = new("LCIL0003", "Exception filter",
        "This catch may emit an unsupported exception filter. Move filtered handling outside the selected method",
        Category, DiagnosticSeverity.Warning, isEnabledByDefault: true);

    /// <inheritdoc />
    public override ImmutableArray<DiagnosticDescriptor> SupportedDiagnostics { get; } = [Boxing, Capture, Filter];

    /// <inheritdoc />
    public override void Initialize(AnalysisContext context)
    {
        context.ConfigureGeneratedCodeAnalysis(GeneratedCodeAnalysisFlags.None);
        context.EnableConcurrentExecution();
        context.RegisterCompilationStartAction(Start);
    }

    static void Start(CompilationStartAnalysisContext context)
    {
        var targets = new HashSet<string>(StringComparer.Ordinal);
        foreach (var file in context.Options.AdditionalFiles)
        {
            context.CancellationToken.ThrowIfCancellationRequested();
            if (Path.GetFileName(file.Path) != TargetsFile) continue;
            var text = file.GetText(context.CancellationToken);
            context.CancellationToken.ThrowIfCancellationRequested();
            if (text is null) continue;
            foreach (var line in text.Lines)
            {
                context.CancellationToken.ThrowIfCancellationRequested();
                var id = text.ToString(line.Span).Trim();
                if (id.StartsWith("M:", StringComparison.Ordinal)) targets.Add(id);
            }
        }
        if (targets.Count == 0) return;

        context.RegisterOperationBlockStartAction(block =>
        {
            block.CancellationToken.ThrowIfCancellationRequested();
            if (block.OwningSymbol is not IMethodSymbol method || method.GetDocumentationCommentId() is not { } id ||
                !targets.Contains(id)) return;
            // Keep the selected method's identity even when an operation belongs to a nested lambda.
            var properties = ImmutableDictionary<string, string?>.Empty.Add("documentationId", id);
            block.RegisterOperationAction(op => CheckConversion(op, properties), OperationKind.Conversion);
            block.RegisterOperationAction(op => CheckLambda(op, properties), OperationKind.AnonymousFunction);
            block.RegisterOperationAction(op => CheckCatch(op, properties), OperationKind.CatchClause);
        });
    }

    static void CheckConversion(OperationAnalysisContext context, ImmutableDictionary<string, string?> properties)
    {
        context.CancellationToken.ThrowIfCancellationRequested();
        var conversion = (IConversionOperation)context.Operation;
        if (conversion.GetConversion().IsBoxing)
            context.ReportDiagnostic(Diagnostic.Create(Boxing, conversion.Syntax.GetLocation(), properties));
    }

    static void CheckLambda(OperationAnalysisContext context, ImmutableDictionary<string, string?> properties)
    {
        context.CancellationToken.ThrowIfCancellationRequested();
        if (context.Operation.Syntax is not LambdaExpressionSyntax lambda) return;
        var flow = context.Operation.SemanticModel?.AnalyzeDataFlow(lambda);
        context.CancellationToken.ThrowIfCancellationRequested();
        if (flow is not { Succeeded: true }) return;
        foreach (var captured in flow.CapturedInside)
        {
            context.CancellationToken.ThrowIfCancellationRequested();
            // A nested lambda can capture a variable declared by this lambda.
            if (flow.VariablesDeclared.Contains(captured, SymbolEqualityComparer.Default)) continue;
            context.ReportDiagnostic(Diagnostic.Create(Capture, lambda.ArrowToken.GetLocation(), properties));
            return;
        }
    }

    static void CheckCatch(OperationAnalysisContext context, ImmutableDictionary<string, string?> properties)
    {
        context.CancellationToken.ThrowIfCancellationRequested();
        if (context.Operation.Syntax is CatchClauseSyntax { Filter: { } filter })
            context.ReportDiagnostic(Diagnostic.Create(Filter, filter.WhenKeyword.GetLocation(), properties));
    }
}
