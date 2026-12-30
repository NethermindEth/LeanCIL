using System.Text.RegularExpressions;

partial class Program
{
    [GeneratedRegex(@"(def Precondition[\s\S]*?: Prop :=) sorry")]
    private static partial Regex OutlinePrecondition { get; }

    [GeneratedRegex(@"(def Postcondition[\s\S]*?: Prop :=) sorry")]
    private static partial Regex OutlinePostcondition { get; }

    [GeneratedRegex(@"(?<![`\w])sorry(?![`\w])")]
    private static partial Regex UnquotedSorry { get; }
}
