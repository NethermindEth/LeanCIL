#:include LeanSource.cs

using System.Buffers;
using System.Globalization;
using System.Text;
using System.Text.RegularExpressions;

/// <summary>How a Lean code block in the documentation is checked; the info string after `lean` selects it.</summary>
enum SnippetKind
{
    /// <summary>No marker: elaborated with exactly its own imports, in a namespace of its own.</summary>
    Checked,
    /// <summary>`excerpt PATH`: the lines are a contiguous range of that verified repository file.</summary>
    Excerpt,
    /// <summary>`extracted`: needs a generated `Extracted` module; imports, commands and names are checked.</summary>
    Extracted,
    /// <summary>`illustrative`: a shape, not code; only its imports, commands and names are checked.</summary>
    Illustrative
}

/// <summary>How the `docs` suite resolves a name cited outside elaborated code.</summary>
enum CitedKind
{
    /// <summary>A `CIL.`-rooted name: a constant or namespace exactly as written.</summary>
    Rooted,
    /// <summary>An unrooted name: also a suffix of a library constant or namespace, or syntax.</summary>
    Library,
    /// <summary>A `bind_` or `cil_` word: a tactic, command or attribute.</summary>
    Keyword
}

/// <summary>A fenced Lean block: <c>Line</c> is the document line of its first code line.</summary>
sealed record LeanBlock(string Document, int Line, SnippetKind Kind, string? Source, string[] Lines);

/// <summary>How a fenced block takes part in a document's walkthrough, which the `docs` suite runs.</summary>
enum WalkthroughKind
{
    /// <summary>`sh run`: each line is a command that is run in order and succeeds.</summary>
    Run,
    /// <summary>`sh run fails`: as `sh run`, except that the last command exits with a failure.</summary>
    RunFails,
    /// <summary>`text stdout`: the standard output of the last command run above it.</summary>
    Stdout,
    /// <summary>`text stderr`: lines that the standard error of that command holds, in a row.</summary>
    Stderr,
    /// <summary>`csharp edit PATH`: each line replaces the line of PATH declaring the same member.</summary>
    Edit
}

/// <summary>A walkthrough block: <c>Line</c> is the document line of its first line, <c>Source</c> an edit's file.
/// </summary>
sealed record WalkthroughBlock(string Document, int Line, WalkthroughKind Kind, string? Source, string[] Lines);

/// <summary>What a walkthrough command exited with and printed.</summary>
sealed record CommandResult(int Code, string Stdout, string Stderr);

/// <summary>A line of Markdown outside every fence.</summary>
sealed record ProseLine(string Document, int Line, string Text);

/// <summary>
/// One parsed document: who reads it, its prose, its Lean blocks, its walkthrough blocks in order and any
/// malformed markers.
/// </summary>
sealed record DocumentPage(string Path, string Audience, ProseLine[] Prose, LeanBlock[] Blocks, string[] Problems,
    WalkthroughBlock[] Walkthrough);

/// <summary>Where a line of the generated snippet batch came from.</summary>
sealed record SnippetOrigin(string Document, int Line);

/// <summary>A generated Lean file, the origin of each line and how many snippets or names it holds.</summary>
sealed record SnippetBatch(string Text, SnippetOrigin?[] Origins, int Count);

/// <summary>
/// The documentation users and agents read (README, docs/, skills/) and the checks that keep its
/// citations, markers and Lean snippets in step with the repository.
/// </summary>
static partial class Documentation
{
    /// <summary>Documents for consumers of the tool and library; the default audience.</summary>
    internal const string Users = "users";

    /// <summary>Documents about LeanCIL's own implementation, validation and evidence.</summary>
    internal const string Maintainers = "maintainers";

    const string Repository = "https://github.com/NethermindEth/LeanCIL/";

    /// <summary>The documents under <paramref name="root"/>, in a stable order.</summary>
    internal static string[] Documents(string root) =>
        new[] { "docs", "skills" }.Select(folder => Path.Combine(root, folder)).Where(Directory.Exists)
            .SelectMany(folder => Directory.EnumerateFiles(folder, "*.md", SearchOption.AllDirectories))
            .Append(Path.Combine(root, "README.md")).Where(File.Exists)
            .Order(StringComparer.Ordinal).ToArray();

    internal static string Relative(string root, string path) => Path.GetRelativePath(root, path).Replace('\\', '/');

    /// <summary>Extensions of the tracked files that are text.</summary>
    static readonly HashSet<string> TextExtensions = new(StringComparer.OrdinalIgnoreCase)
        { ".lean", ".cs", ".md", ".toml", ".json", ".yml", ".txt", ".tsv", ".csv" };

    /// <summary>The bytes below 0x20 that text may not hold: all but tab, line feed and carriage return.</summary>
    static readonly SearchValues<byte> ControlBytes = SearchValues.Create(
        [.. Enumerable.Range(0, 0x20).Where(value => value is not (9 or 10 or 13)).Select(value => (byte)value)]);

    /// <summary>
    /// Whether a character above ASCII shows nothing, shows as a space or reorders the text around it: a
    /// format character such as a zero-width space or a bidirectional override, a line or paragraph
    /// separator, a space other than U+0020, or a control character.
    /// </summary>
    static bool IsInvisible(Rune rune) => Rune.GetUnicodeCategory(rune) is UnicodeCategory.Format
        or UnicodeCategory.LineSeparator or UnicodeCategory.ParagraphSeparator or UnicodeCategory.SpaceSeparator
        or UnicodeCategory.Control;

    /// <summary>
    /// One problem per control byte and per invisible character in the text files among
    /// <paramref name="tracked"/> (paths relative to the root), each read once. A shell that expands a backtick
    /// escape writes a control byte into a docstring, and git then treats the file as binary. A reader of a
    /// diff cannot see an invisible character, and a bidirectional override shows code in another order than
    /// the compiler reads it; source spells such a character as an escape.
    /// </summary>
    internal static List<string> ControlCharacterProblems(string root, IEnumerable<string> tracked)
    {
        var problems = new List<string>();
        foreach (var relative in tracked.Where(path => TextExtensions.Contains(Path.GetExtension(path))))
        {
            var path = Path.Combine(root, relative);
            if (!File.Exists(path)) continue;
            var bytes = File.ReadAllBytes(path);
            var (line, offset) = (1, 0);
            while (bytes.AsSpan(offset).IndexOfAny(ControlBytes) is var found and >= 0)
            {
                line += bytes.AsSpan(offset, found).Count((byte)'\n');
                offset += found;
                problems.Add(
                    $"{relative}:{line}: control byte 0x{bytes[offset]:X2}; text holds only tab and line ends");
                offset++;
            }
            (line, offset) = (1, 0);
            while (bytes.AsSpan(offset).IndexOfAnyInRange((byte)0x80, (byte)0xFF) is var found and >= 0)
            {
                line += bytes.AsSpan(offset, found).Count((byte)'\n');
                offset += found;
                Rune.DecodeFromUtf8(bytes.AsSpan(offset), out var rune, out var consumed);
                if (IsInvisible(rune))
                    problems.Add($"{relative}:{line}: invisible character U+{rune.Value:X4}; write it as an escape");
                offset += consumed;
            }
        }
        return problems;
    }

    /// <summary>
    /// Whether a path under the root names an entry with exactly this spelling, as a case-sensitive
    /// file system on CI resolves it; Windows would also match other cases and trailing dots.
    /// </summary>
    internal static bool ExistsExactly(string root, string path)
    {
        if (!path.StartsWith(root, StringComparison.Ordinal) ||
            path.Length > root.Length && path[root.Length] is not ('/' or '\\'))
            return false;
        var current = root;
        foreach (var segment in path[root.Length..].Split(['/', '\\'], StringSplitOptions.RemoveEmptyEntries))
        {
            if (!Directory.Exists(current) || !Directory.EnumerateFileSystemEntries(current).Any(entry =>
                    string.Equals(Path.GetFileName(entry), segment, StringComparison.Ordinal)))
                return false;
            current = Path.Combine(current, segment);
        }
        return true;
    }

    /// <summary>
    /// Joins a path onto a directory, resolving `.` and `..` by text alone; unlike Path.GetFullPath it
    /// keeps trailing dots and spaces, which Windows would drop and CI would not.
    /// </summary>
    static string Join(string directory, string path)
    {
        var segments = new List<string>(directory.TrimEnd('/', '\\').Split(['/', '\\']));
        foreach (var segment in path.Split(['/', '\\'], StringSplitOptions.RemoveEmptyEntries))
        {
            if (segment == "..") { if (segments.Count > 1) segments.RemoveAt(segments.Count - 1); }
            else if (segment != ".") segments.Add(segment);
        }
        return string.Join(Path.DirectorySeparatorChar, segments);
    }

    /// <summary>Splits a document into prose and Lean blocks; fenced non-Lean code is neither.</summary>
    internal static DocumentPage Read(string root, string path)
    {
        var name = Relative(root, path);
        var lines = File.ReadAllLines(path);
        List<ProseLine> prose = [];
        List<LeanBlock> blocks = [];
        List<WalkthroughBlock> walkthrough = [];
        List<string> problems = [];
        string? audience = null;
        for (var index = 0; index < lines.Length; index++)
        {
            if (Patterns.Audience.Match(lines[index]) is { Success: true } declared)
            {
                if (audience is not null) problems.Add($"{name}:{index + 1}: a document declares one audience");
                audience = declared.Groups["value"].Value;
                if (audience is not (Users or Maintainers))
                    problems.Add($"{name}:{index + 1}: audience must be `{Users}` or `{Maintainers}`");
            }
            var open = Patterns.Fence.Match(lines[index]);
            if (!open.Success)
            {
                prose.Add(new(name, index + 1, lines[index]));
                continue;
            }
            var indent = open.Groups["indent"].Length;
            var fence = open.Groups["fence"].Value;
            var info = open.Groups["info"].Value.Trim().Split((char[])[' ', '\t'],
                StringSplitOptions.RemoveEmptyEntries);
            var first = index + 1;
            var end = first;
            while (end < lines.Length && !Closes(lines[end], fence)) end++;
            if (end == lines.Length) problems.Add($"{name}:{index + 1}: the code fence is never closed");
            // A variant spelling would otherwise hide a Lean block from every check.
            if (info.Length > 0 && info[0] != "lean" && info[0].StartsWith("lean", StringComparison.OrdinalIgnoreCase))
                problems.Add($"{name}:{index + 1}: write the Lean info string as `lean`, not `{info[0]}`");
            else if (info.Length > 0 && info[0] == "lean")
            {
                var code = lines[first..end].Select(line => Unindent(line, indent)).ToArray();
                var words = string.Join(' ', info[1..]);
                if (Marker(info[1..]) is { } marker)
                    blocks.Add(new(name, first + 1, marker.Kind, marker.Source, code));
                else
                    problems.Add($"{name}:{index + 1}: unknown Lean block marker `{words}`; {MarkerForms}");
            }
            // A marked block is checked; a misspelt marker would silently leave it unchecked.
            else if (info.Length > 1 && info[0] is "sh" or "text" or "csharp")
            {
                var code = lines[first..end].Select(line => Unindent(line, indent)).ToArray();
                if (Step(info) is { } step)
                    walkthrough.Add(new(name, first + 1, step.Kind, step.Source, code));
                else
                    problems.Add($"{name}:{index + 1}: unknown `{info[0]}` block marker " +
                        $"`{string.Join(' ', info[1..])}`; {WalkthroughForms}");
            }
            index = end;
        }
        return new(path, audience ?? Users, prose.ToArray(), blocks.ToArray(), problems.ToArray(),
            walkthrough.ToArray());
    }

    static (WalkthroughKind Kind, string? Source)? Step(string[] info) => info switch
    {
        ["sh", "run"] => (WalkthroughKind.Run, null),
        ["sh", "run", "fails"] => (WalkthroughKind.RunFails, null),
        ["text", "stdout"] => (WalkthroughKind.Stdout, null),
        ["text", "stderr"] => (WalkthroughKind.Stderr, null),
        ["csharp", "edit", var source] => (WalkthroughKind.Edit, source),
        _ => null
    };

    static bool Closes(string line, string fence)
    {
        var trimmed = line.Trim();
        return trimmed.Length >= fence.Length && trimmed.All(character => character == fence[0]);
    }

    static string Unindent(string line, int indent)
    {
        var strip = 0;
        while (strip < indent && strip < line.Length && line[strip] is ' ' or '\t') strip++;
        return line[strip..];
    }

    // Markers are deliberately few, so every unelaborated block states why it is not elaborated.
    static (SnippetKind Kind, string? Source)? Marker(string[] words) => words switch
    {
        [] => (SnippetKind.Checked, null),
        ["excerpt", var source] => (SnippetKind.Excerpt, source),
        ["extracted"] => (SnippetKind.Extracted, null),
        ["illustrative"] => (SnippetKind.Illustrative, null),
        _ => null
    };

    /// <summary>A failure for each malformed marker, missing path, unshipped citation or stale excerpt.</summary>
    internal static (List<string> Failures, int References, int Blocks) CheckReferences(string root,
        IEnumerable<DocumentPage> pages)
    {
        var sources = new Dictionary<string, DeclarationSource>(StringComparer.Ordinal);
        var anchors = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);
        HashSet<string> AnchorsOf(string path) =>
            anchors.TryGetValue(path, out var known) ? known : anchors[path] = Anchors(path);
        var commands = Commands(root);
        List<string> failures = [];
        int references = 0, blocks = 0;
        foreach (var page in pages)
        {
            failures.AddRange(page.Problems);
            var userFacing = page.Audience == Users;
            foreach (var line in page.Prose)
            {
                var at = $"{line.Document}:{line.Line}";
                foreach (Match match in Patterns.LineCitation.Matches(line.Text))
                    failures.Add($"{at}: `{match.Value}` cites a source line; cite a declaration name");
                foreach (Match match in Patterns.AnyLink.Matches(line.Text))
                {
                    references++;
                    var target = match.Groups["target"].Value;
                    var hash = target.IndexOf('#');
                    var linked = hash == 0 ? page.Path : LinkedPath(root, page.Path, target);
                    if (linked is null) continue;
                    var relative = Relative(root, linked);
                    if (!linked.StartsWith(root, StringComparison.Ordinal) || !ExistsExactly(root, linked))
                    {
                        failures.Add($"{at}: link target `{target}` does not exist");
                        continue;
                    }
                    if (userFacing && Unshipped(relative))
                        failures.Add($"{at}: `{target}`: {UnshippedReason}");
                    if (hash >= 0 && linked.EndsWith(".md", StringComparison.Ordinal) && File.Exists(linked) &&
                        !AnchorsOf(linked).Contains(target[(hash + 1)..]))
                        failures.Add($"{at}: `{target}` names no heading of {relative}");
                    if (Patterns.NamedLink.Match(match.Value) is { Success: true } named &&
                        Path.GetExtension(linked) is ".lean" or ".cs" && File.Exists(linked))
                    {
                        var label = named.Groups["label"].Value;
                        if (!sources.TryGetValue(linked, out var source))
                            sources[linked] = source = DeclarationSource.Read(linked);
                        if (Problem(label, linked, source) is { } problem)
                            failures.Add($"{at}: `{label}` -> {relative}: {problem}");
                    }
                }
                foreach (Match match in Patterns.CodeSpan.Matches(line.Text))
                {
                    var span = match.Groups["span"].Value;
                    if (Patterns.RepositoryPath.IsMatch(span))
                    {
                        references++;
                        var path = span.TrimEnd('/');
                        if (!ExistsExactly(root, Join(root, path)))
                            failures.Add($"{at}: `{span}` does not exist");
                    }
                    if (userFacing && (Unshipped(span) || Patterns.TestModule.IsMatch(span)))
                        failures.Add($"{at}: `{span}`: {UnshippedReason}");
                    if (Patterns.CommandSpan.Match(span) is { Success: true } command)
                    {
                        references++;
                        if (!commands.Contains(command.Value))
                            failures.Add($"{at}: `{command.Value}` {NotCommand}");
                    }
                }
            }
            foreach (var block in page.Blocks)
            {
                blocks++;
                failures.AddRange(CheckBlock(root, block, userFacing, commands));
            }
            failures.AddRange(CheckWalkthrough(root, page));
        }
        return (failures, references, blocks);
    }

    const string WalkthroughForms =
        "use `sh run`, `sh run fails`, `text stdout`, `text stderr` or `csharp edit <path>`, or no marker";

    /// <summary>The programs a `sh run` block may start: the tool, and the build of an example project.</summary>
    static readonly string[] WalkthroughCommands = ["leancil ", "dotnet build Examples/"];

    /// <summary>The line of an output block that stands for any run of output lines.</summary>
    internal const string Elision = "...";

    /// <summary>The commands of a `sh run` block with the document line of each.</summary>
    internal static IEnumerable<(string Command, int Line)> CommandLines(WalkthroughBlock block) =>
        block.Lines.Select((line, offset) => (Command: line.Trim(), Line: block.Line + offset))
            .Where(entry => entry.Command.Length != 0);

    /// <summary>
    /// A failure for each walkthrough block that cannot be run or compared as written: a command the suite
    /// does not run, an output block with no command above it, or an edit that names no single source line.
    /// </summary>
    static IEnumerable<string> CheckWalkthrough(string root, DocumentPage page)
    {
        var ran = false;
        foreach (var block in page.Walkthrough)
        {
            var at = $"{block.Document}:{block.Line}";
            switch (block.Kind)
            {
                case WalkthroughKind.Run or WalkthroughKind.RunFails:
                    ran = true;
                    if (!CommandLines(block).Any()) yield return $"{at}: the `sh run` block holds no command";
                    foreach (var (command, line) in CommandLines(block))
                        if (!WalkthroughCommands.Any(start => command.StartsWith(start, StringComparison.Ordinal)))
                            yield return $"{block.Document}:{line}: a `sh run` block runs only `leancil` and " +
                                "`dotnet build Examples/...` commands; leave other commands in an unmarked block";
                    break;
                case WalkthroughKind.Stdout or WalkthroughKind.Stderr:
                    if (!ran) yield return $"{at}: the output block follows no `sh run` block of its document";
                    break;
                case WalkthroughKind.Edit:
                    if (EditProblem(root, block) is { } problem) yield return $"{at}: {problem}";
                    break;
            }
        }
    }

    // What an edit line and the source line it replaces share: the member's declaration before its body.
    static string? Declaration(string line) =>
        line.IndexOf("=>", StringComparison.Ordinal) is var arrow and >= 0 ? line[..arrow].Trim() : null;

    static string? EditProblem(string root, WalkthroughBlock block)
    {
        var source = block.Source!;
        var path = Join(root, source);
        if (!source.StartsWith("Examples/", StringComparison.Ordinal) || !ExistsExactly(root, path) ||
            !File.Exists(path))
            return $"edit source `{source}` is not a file under Examples/";
        return Edited(File.ReadAllLines(path), block, out var problem) is null ? problem : null;
    }

    /// <summary>
    /// `source` with each line of the edit `block` in place of the one line declaring the same member, keeping
    /// that line's indentation; null, with the reason, when a line names no member or not exactly one line.
    /// </summary>
    internal static string[]? Edited(string[] source, WalkthroughBlock block, out string? problem)
    {
        var edited = (string[])source.Clone();
        problem = null;
        foreach (var line in block.Lines.Where(line => line.Trim().Length != 0))
        {
            if (Declaration(line) is not { } declaration)
            {
                problem = $"edit line `{line.Trim()}` is not an expression-bodied member (`... => ...`)";
                return null;
            }
            var targets = Enumerable.Range(0, source.Length)
                .Where(index => Declaration(source[index]) == declaration).ToArray();
            if (targets.Length != 1)
            {
                problem = $"`{declaration}` is declared on {targets.Length} lines of `{block.Source}`, not one";
                return null;
            }
            var original = source[targets[0]];
            edited[targets[0]] = original[..(original.Length - original.TrimStart().Length)] + line.Trim();
        }
        return edited;
    }

    /// <summary>
    /// Output as the walkthrough compares it: line ends and trailing blank lines dropped, each SHA-256 and each
    /// source `line:column` named rather than spelt, since both vary with the machine or an unrelated edit.
    /// </summary>
    internal static string[] NormalizedOutput(IEnumerable<string> lines)
    {
        var normalized = lines.Select(line => Patterns.SourcePosition.Replace(
            Patterns.Sha256.Replace(line.TrimEnd(), "<sha256>"), "${file}:<line>:<column>")).ToList();
        while (normalized.Count > 0 && normalized[^1].Length == 0) normalized.RemoveAt(normalized.Count - 1);
        return [.. normalized];
    }

    /// <summary>
    /// Runs the document's walkthrough through `run` and `edit` and returns a failure for each command that
    /// exits otherwise than documented and each output block the command's output does not match. A
    /// `text stdout` block is the whole standard output, where a line `...` stands for any lines; a
    /// `text stderr` block is lines standard error holds in a row. Commands stop at the first unexpected exit.
    /// </summary>
    internal static List<string> RunWalkthrough(DocumentPage page, Func<string, CommandResult> run,
        Action<WalkthroughBlock> edit)
    {
        List<string> failures = [];
        CommandResult? last = null;
        var lastCommand = "";
        foreach (var block in page.Walkthrough)
        {
            switch (block.Kind)
            {
                case WalkthroughKind.Edit:
                    edit(block);
                    break;
                case WalkthroughKind.Run or WalkthroughKind.RunFails:
                    var commands = CommandLines(block).ToArray();
                    foreach (var (command, line) in commands)
                    {
                        var fails = block.Kind == WalkthroughKind.RunFails && line == commands[^1].Line;
                        (last, lastCommand) = (run(command), command);
                        if (last.Code != 0 == fails) continue;
                        failures.Add($"{block.Document}:{line}: `{command}` " + (fails
                            ? "is documented to fail and succeeded"
                            : $"exited with {last.Code}:\n{last.Stderr.TrimEnd()}\n{last.Stdout.TrimEnd()}"));
                        return failures;
                    }
                    break;
                case WalkthroughKind.Stdout or WalkthroughKind.Stderr when last is not null:
                    var whole = block.Kind == WalkthroughKind.Stdout;
                    var printed = NormalizedOutput((whole ? last.Stdout : last.Stderr).ReplaceLineEndings("\n")
                        .Split('\n'));
                    if (OutputProblem(block, printed, whole) is { } problem)
                        failures.Add($"{problem}\n    of `{lastCommand}`, which printed on standard " +
                            $"{(whole ? "output" : "error")}:\n" +
                            string.Join('\n', printed.Select(line => "      " + line)));
                    break;
            }
        }
        return failures;
    }

    // Null when `printed` is the block's lines, with any lines for each elision; otherwise the first documented
    // line that is not printed where the block says, at its document line.
    static string? OutputProblem(WalkthroughBlock block, string[] printed, bool whole)
    {
        var documented = NormalizedOutput(block.Lines);
        var lines = whole ? documented : [Elision, .. documented, Elision];
        // Document line of `lines[index]`; the implied elisions of a stderr block are not in the document.
        int LineOf(int index) =>
            block.Line + Math.Clamp(index - (whole ? 0 : 1), 0, Math.Max(0, documented.Length - 1));
        var position = 0;
        for (var start = 0; start < lines.Length;)
        {
            var anchored = start == 0;
            if (lines[start] == Elision)
            {
                start++;
                anchored = false;
                if (start == lines.Length) return null;
            }
            var end = start;
            while (end < lines.Length && lines[end] != Elision) end++;
            var segment = lines[start..end];
            var last = end == lines.Length;
            // The first segment starts the output and the last one ends it, unless an elision says otherwise.
            int[] candidates = anchored ? [position]
                : last ? [printed.Length - segment.Length]
                : [.. Enumerable.Range(position, Math.Max(0, printed.Length - segment.Length - position + 1))];
            var found = candidates.Where(candidate => candidate >= position &&
                candidate + segment.Length <= printed.Length &&
                printed.AsSpan(candidate, segment.Length).SequenceEqual(segment)).Cast<int?>().FirstOrDefault();
            if (found is null)
            {
                // Name the first documented line that differs where the most of the segment is printed.
                int Shared(int candidate)
                {
                    var shared = 0;
                    while (shared < segment.Length && candidate + shared < printed.Length &&
                           printed[candidate + shared] == segment[shared]) shared++;
                    return shared;
                }
                var expected = candidates.Where(candidate => candidate >= position).DefaultIfEmpty(position)
                    .MaxBy(Shared);
                var offset = Shared(expected);
                var instead = !anchored && !last ? "the command does not print it after the lines above"
                    : expected + offset < printed.Length ? $"the command prints `{printed[expected + offset]}`"
                    : "the command prints nothing more";
                return $"{block.Document}:{LineOf(start + Math.Min(offset, segment.Length - 1))}: documented " +
                    $"`{segment[Math.Min(offset, segment.Length - 1)]}`, but {instead}";
            }
            position = found.Value + segment.Length;
            if (last && anchored && position != printed.Length)
                return $"{block.Document}:{LineOf(end - 1)}: the command prints more after the documented " +
                    $"lines: `{printed[position]}`";
            start = end;
        }
        return null;
    }

    /// <summary>The document whose suite table lists every name <c>scripts/Test.cs --suite</c> accepts.</summary>
    internal const string SuiteDocument = "docs/VALIDATION.md";

    /// <summary>The heading the suite table sits under, up to the next heading.</summary>
    internal const string SuiteHeading = "## Suites";

    /// <summary>
    /// A failure for each registered suite the table under <see cref="SuiteHeading"/> omits, and for
    /// each row that repeats a suite or names one the runner does not accept.
    /// </summary>
    internal static List<string> CheckSuiteTable(string root, DocumentPage page, IReadOnlyCollection<string> suites)
    {
        List<string> failures = [];
        var heading = Array.FindIndex(page.Prose, line => line.Text.TrimEnd() == SuiteHeading);
        var document = Relative(root, page.Path);
        if (heading < 0)
            return [$"{document}: no `{SuiteHeading}` table lists the suites `scripts/Test.cs` accepts"];
        HashSet<string> listed = new(StringComparer.Ordinal);
        foreach (var line in page.Prose.Skip(heading + 1).TakeWhile(line => !Patterns.Heading.IsMatch(line.Text)))
        {
            if (Patterns.SuiteRow.Match(line.Text) is not { Success: true } row) continue;
            var name = row.Groups["name"].Value;
            if (!listed.Add(name))
                failures.Add($"{line.Document}:{line.Line}: suite `{name}` is listed twice");
            else if (!suites.Contains(name))
                failures.Add($"{line.Document}:{line.Line}: `{name}` is not a suite `scripts/Test.cs` accepts");
        }
        failures.AddRange(suites.Where(name => !listed.Contains(name))
            .Select(name => $"{document}: suite `{name}` is missing from the `{SuiteHeading}` table"));
        return failures;
    }

    const string MarkerForms = "use none, `excerpt <path>`, `extracted` or `illustrative`";

    const string UnshippedReason =
        "Tests/ is not shipped; cite Examples/Proofs or a checked snippet, or address the document to maintainers";

    const string NotCommand = "is not a LeanCIL command, tactic or attribute";

    /// <summary>The proofs users copy from, relative to the repository root.</summary>
    internal const string ExampleProofs = "Examples/Proofs";

    /// <summary>The consumer fixture imports the shipped umbrella without implementation modules.</summary>
    internal const string PublicProofFixture = "Tests/PublicProofSurface.lean";

    /// <summary>Dispatch and value-check helpers are not consumer proof interfaces.</summary>
    static readonly HashSet<string> ProofImplementationNames =
    [
        "pureArity", "scalars", "instructionStep", "staticInstruction", "checkedIntrinsic",
        "checkedValue", "numericValue", "checkedAt", "instruction", "memoryInstruction",
        "otherMemoryInstruction", "observerCount", "unspecifiedOperands", "runModel", "observedCall",
        "intrinsicCall", "featureCall", "referenceCompareCall", "referenceSubtractCall", "typedTransferCall",
        "skipInitCall"
    ];

    /// <summary>Keep the consumer fixture on the umbrella and away from evaluator implementation names.</summary>
    internal static IEnumerable<string> PublicProofProblems(string document, string[] lines)
    {
        var imports = 0;
        for (var index = 0; index < lines.Length; index++)
        {
            var line = StripComment(lines[index]);
            if (line.TrimStart().StartsWith("import ", StringComparison.Ordinal))
            {
                imports++;
                if (line.Trim() != "import CIL")
                    yield return $"{document}:{index + 1}: public proof fixtures must import only `CIL`";
            }
            foreach (var name in Patterns.SimpName.Matches(line).Select(match => match.Value).Distinct())
                if (ProofImplementationNames.Contains(name.Split('.')[^1]))
                    yield return $"{document}:{index + 1}: `{name}` is an implementation helper, " +
                        "not part of the public proof surface";
        }
        if (imports != 1)
            yield return $"{document}: the public proof fixture must have exactly one `import CIL`";
    }

    /// <summary>
    /// The interpreter's own functions, by full name: the instruction dispatchers, the run and invocation
    /// loops with their equations, and the checks of arguments and results. A proof whose simp list names one
    /// runs the method by unfolding the interpreter and breaks when it changes.
    /// </summary>
    static readonly string[] EvaluatorInternals =
    [
        "CIL.step", "CIL.Safety.step", "CIL.Safety.run", "CIL.Safety.invoke", "CIL.Safety.pureArity",
        "CIL.Safety.runWith", "CIL.Safety.invokeWith", "CIL.Safety.run_zero", "CIL.Safety.run_succ",
        "CIL.Safety.invoke_eq",
        "CIL.Safety.scalars", "CIL.Safety.instructionStep", "CIL.Safety.staticInstruction",
        "CIL.Safety.checkedIntrinsic", "CIL.Safety.checkedValue", "CIL.Safety.numericValue",
        "CIL.Safety.checkedAt", "CIL.Safety.formValue", "CIL.Safety.storeValue",
        "CIL.Safety.instruction", "CIL.Safety.memoryInstruction", "CIL.Safety.otherMemoryInstruction",
        "CIL.Safety.observerCount", "CIL.Safety.unspecifiedOperands", "CIL.Safety.runModel",
        "CIL.Safety.observedCall", "CIL.Safety.intrinsicCall", "CIL.Safety.featureCall",
        "CIL.Safety.referenceCompareCall", "CIL.Safety.referenceSubtractCall", "CIL.Safety.typedTransferCall",
        "CIL.Safety.skipInitCall", "CIL.Value.hasUnspecified", "CIL.Safety.Value.hasUnspecified",
        "Except.mapError", "Bind.bind", "Except.bind", "Pure.pure", "Except.pure"
    ];

    const string InternalReason =
        "is an evaluator internal; step with `cil_checked_steps` and pass a fact about the operation instead";

    /// <summary>
    /// A failure for each evaluator internal a simp list of the lines names, by any suffix of its full name;
    /// a name the lines bind with `have` is a hypothesis.
    /// </summary>
    internal static IEnumerable<string> SimpListProblems(string document, int firstLine, string[] lines)
    {
        var text = string.Join('\n', lines.Select(StripComment));
        var bound = Patterns.Have.Matches(text).Select(match => match.Groups["name"].Value).ToHashSet();
        foreach (Match call in Patterns.SimpList.Matches(text))
        {
            var start = call.Index + call.Length;
            var depth = 1;
            var end = start;
            for (; end < text.Length && depth > 0; end++)
                depth += text[end] switch { '[' => 1, ']' => -1, _ => 0 };
            var line = firstLine + text[..call.Index].Count(character => character == '\n');
            foreach (var name in Patterns.SimpName.Matches(text[start..Math.Max(start, end - 1)])
                         .Select(match => match.Value).Distinct())
                if (!bound.Contains(name) && EvaluatorInternals.Any(full =>
                        full == name || full.EndsWith("." + name, StringComparison.Ordinal)))
                    yield return $"{document}:{line}: the simp list names `{name}`, which {InternalReason}";
        }
    }

    /// <summary>
    /// A failure for each example proof whose simp list names an evaluator internal, and for each of its
    /// theorems whose axioms the file does not print.
    /// </summary>
    internal static List<string> CheckExamples(string root)
    {
        List<string> failures = [];
        var folder = Path.Combine(root, ExampleProofs);
        var paths = Directory.Exists(folder) ? Directory.EnumerateFiles(folder, "*.lean") : [];
        var fixture = Path.Combine(root, PublicProofFixture);
        if (File.Exists(fixture)) paths = paths.Append(fixture);
        foreach (var path in paths.Order(StringComparer.Ordinal))
        {
            var document = Relative(root, path);
            var lines = File.ReadAllLines(path);
            failures.AddRange(SimpListProblems(document, 1, lines));
            if (document == PublicProofFixture) failures.AddRange(PublicProofProblems(document, lines));
            var printed = lines.Select(line => Patterns.PrintAxioms.Match(line)).Where(match => match.Success)
                .Select(match => match.Groups["name"].Value.Split('.')[^1]).ToHashSet(StringComparer.Ordinal);
            for (var index = 0; index < lines.Length; index++)
                if (Patterns.Theorem.Match(lines[index]) is { Success: true } theorem &&
                    !printed.Contains(theorem.Groups["name"].Value.Split('.')[^1]))
                    failures.Add($"{document}:{index + 1}: theorem `{theorem.Groups["name"].Value}` has no " +
                        "`#print axioms` line; print its axioms after it");
        }
        return failures;
    }

    /// <summary>The longest Lean line the repository's style allows, in or out of the documentation.</summary>
    const int LeanLineLimit = 100;

    static string ModulePath(string module) => $"{module.Replace('.', '/')}.lean";

    // GitHub's heading anchors: lowercased, punctuation dropped, spaces to hyphens, repeats numbered.
    static HashSet<string> Anchors(string path)
    {
        var anchors = new HashSet<string>(StringComparer.Ordinal);
        foreach (var line in File.ReadLines(path))
        {
            if (Patterns.ExplicitAnchor.Match(line) is { Success: true } named)
                anchors.Add(named.Groups["name"].Value);
            if (Patterns.Heading.Match(line) is not { Success: true } heading) continue;
            var slug = Patterns.AnchorPunctuation.Replace(heading.Groups["text"].Value.Trim().ToLowerInvariant(), "")
                .Replace(' ', '-');
            var unique = slug;
            for (var repeat = 1; !anchors.Add(unique); repeat++) unique = $"{slug}-{repeat}";
        }
        return anchors;
    }

    // Tests/ holds the repository's regression fixtures; the tool ships CIL/ and Examples/ stays readable.
    static bool Unshipped(string relative) => relative.StartsWith("Tests/", StringComparison.Ordinal);

    // The local file a Markdown link names, or null for an anchor or an external site.
    static string? LinkedPath(string root, string document, string target)
    {
        var path = target.Split('#')[0];
        if (path.Length == 0 || path.StartsWith("mailto:", StringComparison.Ordinal)) return null;
        foreach (var form in new[] { "blob/main/", "tree/main/" })
            if (path.StartsWith(Repository + form, StringComparison.Ordinal))
                return Join(root, path[(Repository.Length + form.Length)..]);
        if (path.Contains("://", StringComparison.Ordinal)) return null;
        return Join(Path.GetDirectoryName(document)!, path);
    }

    static IEnumerable<string> CheckBlock(string root, LeanBlock block, bool userFacing, HashSet<string> commands)
    {
        var at = $"{block.Document}:{block.Line}";
        for (var offset = 0; offset < block.Lines.Length; offset++)
        {
            if (Patterns.Import.Match(block.Lines[offset]) is { Success: true } import &&
                ImportProblem(root, import.Groups["module"].Value, block.Kind) is { } problem)
                yield return $"{block.Document}:{block.Line + offset}: {problem}";
            if (block.Lines[offset].Length > LeanLineLimit)
                yield return $"{block.Document}:{block.Line + offset}: the Lean line has " +
                    $"{block.Lines[offset].Length} characters; wrap it within {LeanLineLimit}";
        }
        switch (block.Kind)
        {
            case SnippetKind.Checked when block.Lines.Any(line => Patterns.Extraction.IsMatch(StripComment(line))):
                yield return $"{at}: the block needs an extraction; mark it `excerpt <path>` or `extracted`";
                break;
            case SnippetKind.Excerpt:
                if (ExcerptProblem(root, block, userFacing) is { } problem) yield return $"{at}: {problem}";
                yield break;
        }
        for (var offset = 0; offset < block.Lines.Length; offset++)
            foreach (Match command in Patterns.Command.Matches(StripComment(block.Lines[offset])))
                if (!commands.Contains(command.Value))
                    yield return $"{block.Document}:{block.Line + offset}: `{command.Value}` {NotCommand}";
        foreach (var problem in SimpListProblems(block.Document, block.Line, block.Lines)) yield return problem;
    }

    static string StripComment(string line) => line.Split("--")[0];

    // Snippets import the library, Lean's own modules and, with an extraction, its generated modules.
    static string? ImportProblem(string root, string module, SnippetKind kind)
    {
        if (module is "Lean" or "Std" || module.StartsWith("Lean.", StringComparison.Ordinal) ||
            module.StartsWith("Std.", StringComparison.Ordinal))
            return null;
        if (module is "Extracted" or "ExtractedSymbols" || module.StartsWith("Extracted.", StringComparison.Ordinal) ||
            module.StartsWith("ExtractedSymbols.", StringComparison.Ordinal))
            return kind == SnippetKind.Checked ? $"`import {module}` needs an extraction; mark the block" : null;
        if (module == "CIL" || module.StartsWith("CIL.", StringComparison.Ordinal))
            return File.Exists(Path.Combine(root, ModulePath(module))) ? null
                : $"`import {module}` names no library module";
        return kind == SnippetKind.Excerpt ? null : $"`import {module}` is not a library module";
    }

    // An excerpt is a contiguous range of whole source lines, which may be dedented as a block: an elided
    // or truncated line could hide a hypothesis or a `sorry` the reader never sees.
    static string? ExcerptProblem(string root, LeanBlock block, bool userFacing)
    {
        var source = block.Source!;
        var path = Path.GetFullPath(Path.Combine(root, source));
        if (!path.StartsWith(root, StringComparison.Ordinal) || !File.Exists(path))
            return $"excerpt source `{source}` does not exist";
        if (userFacing && Unshipped(source)) return $"excerpt source `{source}`: {UnshippedReason}";
        var excerpt = Dedented(block.Lines.SkipWhile(IsBlank).Reverse().SkipWhile(IsBlank).Reverse().ToArray());
        if (excerpt.Length == 0) return "the excerpt is empty";
        var lines = File.ReadAllLines(path).Select(line => line.TrimEnd()).ToArray();
        for (var start = 0; start + excerpt.Length <= lines.Length; start++)
            if (lines[start].TrimStart() == excerpt[0].TrimStart() &&
                Dedented(lines[start..(start + excerpt.Length)]).SequenceEqual(excerpt, StringComparer.Ordinal))
                return null;
        // Name the first line no range of the source continues, so the author sees where the excerpt drifted.
        var matched = 1;
        for (var start = 0; start < lines.Length; start++)
            for (var length = matched + 1; length <= excerpt.Length && start + length <= lines.Length; length++)
            {
                if (!Dedented(lines[start..(start + length)]).SequenceEqual(excerpt[..length], StringComparer.Ordinal))
                    break;
                matched = length;
            }
        return lines.Any(line => line.TrimStart() == excerpt[0].TrimStart())
            ? $"excerpt line `{excerpt[matched].Trim()}` does not follow the previous ones in `{source}`"
            : $"excerpt line `{excerpt[0].Trim()}` is not in `{source}`";
    }

    static bool IsBlank(string line) => line.Trim().Length == 0;

    /// <summary>The lines, right-trimmed, with the indentation they share removed; blank lines are empty.</summary>
    static string[] Dedented(string[] lines)
    {
        var trimmed = lines.Select(line => line.TrimEnd()).ToArray();
        var indent = trimmed.Where(line => line.Length != 0)
            .Select(line => line.Length - line.TrimStart().Length).DefaultIfEmpty(0).Min();
        return [.. trimmed.Select(line => line.Length == 0 ? "" : line[indent..])];
    }

    /// <summary>Every `bind_` and `cil_` command, tactic and attribute the library declares.</summary>
    internal static HashSet<string> Commands(string root)
    {
        var library = Path.Combine(root, "CIL");
        var names = new HashSet<string>(StringComparer.Ordinal);
        if (!Directory.Exists(library)) return names;
        foreach (var file in Directory.EnumerateFiles(library, "*.lean", SearchOption.AllDirectories))
            foreach (Match match in Patterns.DeclaredCommand.Matches(File.ReadAllText(file)))
                names.Add(match.Groups["name"].Value);
        return names;
    }

    /// <summary>
    /// One Lean file per distinct import set, holding every checked snippet with exactly that set, each
    /// in a namespace of its own; no import is implied, so a snippet's import list is shown sufficient.
    /// </summary>
    internal static SnippetBatch[] Snippets(IEnumerable<DocumentPage> pages)
    {
        static (string Module, int Offset)[] Imports(LeanBlock block) => block.Lines
            .Select((line, offset) => (Patterns.Import.Match(line).Groups["module"].Value, offset))
            .Where(import => import.Item1 != "").DistinctBy(import => import.Item1).ToArray();
        var batches = new List<SnippetBatch>();
        var checkedBlocks = pages.SelectMany(page => page.Blocks).Where(block => block.Kind == SnippetKind.Checked);
        var groups = checkedBlocks.GroupBy(block =>
            string.Join(' ', Imports(block).Select(import => import.Module).Order(StringComparer.Ordinal)));
        foreach (var group in groups)
        {
            var batch = new BatchWriter();
            var first = group.First();
            foreach (var (module, offset) in Imports(first))
                batch.Emit($"import {module}", new(first.Document, first.Line + offset));
            foreach (var block in group)
            {
                batch.Emit($"namespace DocSnippet{++batch.Count}");
                for (var offset = 0; offset < block.Lines.Length; offset++)
                    batch.Emit(Patterns.Import.IsMatch(block.Lines[offset]) ? "" : block.Lines[offset],
                        new(block.Document, block.Line + offset));
                batch.Emit($"end DocSnippet{batch.Count}");
            }
            batches.Add(batch.Finish());
        }
        return batches.ToArray();
    }

    /// <summary>
    /// One Lean file importing every library module and probing each name that prose and unelaborated
    /// blocks cite, by the rules of <see cref="CitedNames"/>; a name that is a module or module folder of
    /// <paramref name="library"/> is not probed.
    /// </summary>
    internal static SnippetBatch Names(string library, IEnumerable<DocumentPage> pages)
    {
        var batch = new BatchWriter();
        var modules = Directory.EnumerateFiles(Path.Combine(library, "CIL"), "*.lean", SearchOption.AllDirectories)
            .Select(path => Path.ChangeExtension(Relative(library, path), null).Replace('/', '.'))
            .Prepend("CIL").Order(StringComparer.Ordinal);
        foreach (var module in modules) batch.Emit($"import {module}");
        foreach (var line in NameProbe.Split('\n')) batch.Emit(line);
        var cited = CitedNames(library, pages.ToArray()).ToArray();
        foreach (var kind in Enum.GetValues<CitedKind>())
        {
            batch.Emit($"#doc_names {kind.ToString().ToLowerInvariant()}");
            foreach (var (_, name, origin) in cited.Where(name => name.Kind == kind))
            {
                batch.Emit($"  \"{name}\"", origin);
                batch.Count++;
            }
        }
        return batch.Finish();
    }

    sealed class BatchWriter
    {
        readonly StringBuilder text = new();
        readonly List<SnippetOrigin?> origins = [];
        internal int Count;

        internal void Emit(string line, SnippetOrigin? origin = null)
        {
            text.Append(line).Append('\n');
            origins.Add(origin);
        }

        internal SnippetBatch Finish() => new(text.ToString(), origins.ToArray(), Count);
    }

    /// <summary>
    /// The cited names, each with its kind and where it is cited.
    /// `CIL.`-rooted names in prose or an unelaborated block are <see cref="CitedKind.Rooted"/>, minus module names.
    /// A code span in prose that is wholly a `bind_` or `cil_` word is <see cref="CitedKind.Keyword"/>.
    /// One that is a snake_case word, possibly with a camelCase head, is <see cref="CitedKind.Library"/>.
    /// So is a dotted name with a capitalised first component, unless it is a file name or has a foreign root.
    /// Neither kind covers a name a documentation Lean block declares, nor, for maintainers, one under Tests/.
    /// </summary>
    static IEnumerable<(CitedKind Kind, string Name, SnippetOrigin Origin)> CitedNames(string root,
        DocumentPage[] pages)
    {
        var seen = new HashSet<(string, string, int)>();
        bool IsModule(string name) => File.Exists(Path.Combine(root, name)) ||
            File.Exists(Path.Combine(root, ModulePath(name))) ||
            Directory.Exists(Path.Combine(root, name.Replace('.', '/')));
        var documented = DeclaredNames(pages.SelectMany(page => page.Blocks).Select(block =>
            string.Join('\n', block.Lines)));
        var tests = Path.Combine(root, "Tests");
        var fixtures = pages.Any(page => page.Audience == Maintainers) && Directory.Exists(tests)
            ? DeclaredNames(Directory.EnumerateFiles(tests, "*.lean", SearchOption.AllDirectories)
                .Select(File.ReadAllText))
            : [];
        IEnumerable<(string Text, bool Prose, SnippetOrigin Origin)> Texts(DocumentPage page)
        {
            foreach (var line in page.Prose)
                foreach (Match span in Patterns.CodeSpan.Matches(line.Text))
                    yield return (span.Groups["span"].Value, true, new(line.Document, line.Line));
            foreach (var block in page.Blocks.Where(block => block.Kind is SnippetKind.Extracted
                         or SnippetKind.Illustrative))
                for (var offset = 0; offset < block.Lines.Length; offset++)
                    yield return (StripComment(block.Lines[offset]), false,
                        new(block.Document, block.Line + offset));
        }
        foreach (var page in pages)
            foreach (var (text, prose, origin) in Texts(page))
            {
                foreach (Match match in Patterns.LibraryName.Matches(text))
                    if (!IsModule(match.Value) && seen.Add((match.Value, origin.Document, origin.Line)))
                        yield return (CitedKind.Rooted, match.Value, origin);
                if (!prose || Unrooted(text) is not { } kind || documented.Contains(text) ||
                    page.Audience == Maintainers && fixtures.Contains(text) ||
                    !seen.Add((text, origin.Document, origin.Line)))
                    continue;
                yield return (kind, text, origin);
            }
    }

    // Each name `sources` declare or bind with `have`, and each dotted suffix of it a citation could write.
    static HashSet<string> DeclaredNames(IEnumerable<string> sources)
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        foreach (var source in sources)
            foreach (var match in Patterns.LeanDeclaration.Matches(source).Concat(Patterns.Have.Matches(source)))
            {
                var name = match.Groups["name"].Value;
                names.Add(name);
                for (var dot = name.IndexOf('.'); dot >= 0; dot = name.IndexOf('.', dot + 1))
                    names.Add(name[(dot + 1)..]);
            }
        return names;
    }

    // Roots of names the probed library cannot hold: generated, example, test and .NET names.
    static readonly string[] ForeignRoots = ["Extracted", "ExtractedSymbols", "Examples", "Tests", "System"];

    static readonly string[] FileExtensions =
        ["lean", "olean", "cs", "csproj", "props", "md", "json", "toml", "yml", "dll", "exe", "txt"];

    static CitedKind? Unrooted(string span)
    {
        if (Patterns.CommandSpan.Match(span) is { Success: true } command && command.Length == span.Length)
            return CitedKind.Keyword;
        if (Patterns.SnakeName.IsMatch(span)) return CitedKind.Library;
        if (!Patterns.CapitalDottedName.IsMatch(span) || Patterns.LibraryName.IsMatch(span)) return null;
        var parts = span.Split('.');
        return ForeignRoots.Contains(parts[0]) || FileExtensions.Contains(parts[^1]) ? null : CitedKind.Library;
    }

    const string NameProbe = """
        open Lean Elab Command in
        /-- Fails at each cited name the imported library does not resolve. A `rooted` name must be a
        constant or namespace as written; a `keyword` name must start a tactic, command or other syntax,
        or be an attribute. A `library` name may be any of these, or a suffix of a constant or
        namespace of a `CIL` module. A dotted one is Lean's only when the part before its last
        component is a namespace, so .NET names such as `X86.Aes.Encrypt` are not probed. -/
        elab "#doc_names " kind:ident names:str* : command => do
          let environment <- getEnv
          let mut lastNames : Std.HashMap String (Array Name) := {}
          let mut spaces : Array Name := #[]
          if kind.getId == `library then
            let modules := environment.header.moduleNames.zip environment.header.moduleData
            for (module, data) in modules do
              if module.getRoot == `CIL then
                for constant in data.constNames do
                  if let .str _ last := constant then
                    lastNames := lastNames.alter last fun names => some ((names.getD #[]).push constant)
            for space in environment.getNamespaces do
              if let .str _ last := space then
                if space.getRoot == `CIL then
                  spaces := spaces.push space
                  lastNames := lastNames.alter last fun names => some ((names.getD #[]).push space)
          let categories := (Parser.parserExtension.getState environment).categories
          for literal in names do
            let name := literal.getString.toName
            let exact := environment.contains name || environment.isNamespace name
            let syntactic := isAttribute environment name ||
              categories.toList.any fun (_, category) => category.tables.leadingTable.contains name
            let suffix := match name with
              | .str _ last => (lastNames.getD last #[]).any name.isSuffixOf
              | _ => false
            let owner := name.getPrefix
            let lean := owner.isAnonymous || environment.isNamespace owner ||
              spaces.any owner.isSuffixOf
            let resolved := match kind.getId with
              | `rooted => exact
              | `keyword => syntactic
              | _ => !lean || exact || syntactic || suffix
            unless resolved do
              logErrorAt literal m!"unknown library name {name}"
        """;

    /// <summary>
    /// The diagnostics of an elaborated batch, each attributed to its document line; any error, warning or
    /// `sorryAx` fails. Diagnostics outside every snippet are reported against the batch itself.
    /// </summary>
    internal static List<string> Diagnostics(SnippetBatch batch, string batchPath, string output)
    {
        List<string> failures = [];
        var lines = output.ReplaceLineEndings("\n").Split('\n');
        for (var index = 0; index < lines.Length; index++)
        {
            var match = Patterns.Diagnostic.Match(lines[index]);
            if (!match.Success)
            {
                if (lines[index].Contains("sorryAx", StringComparison.Ordinal))
                    failures.Add($"a checked snippet depends on sorryAx: {lines[index].Trim()}");
                continue;
            }
            if (match.Groups["severity"].Value == "info") continue;
            var message = new StringBuilder(match.Groups["message"].Value);
            while (index + 1 < lines.Length && !Patterns.Diagnostic.IsMatch(lines[index + 1]) &&
                   lines[index + 1].Length != 0)
                message.Append("\n    ").Append(lines[++index]);
            var line = int.Parse(match.Groups["line"].Value) - 1;
            var origin = line >= 0 && line < batch.Origins.Length ? batch.Origins[line] : null;
            var at = origin is null ? $"{batchPath}:{line + 1}" : $"{origin.Document}:{origin.Line}";
            failures.Add($"{at}: {match.Groups["severity"].Value}: {message}");
        }
        return failures;
    }

    // Null when `label` is still present in `source`, otherwise why it is not.
    static string? Problem(string label, string target, DeclarationSource source)
    {
        if (label.Length > 1 && label[0] == '"' && label[^1] == '"')
            return source.Text.Contains(label, StringComparison.Ordinal) ? null
                : "the string literal is not in the file";
        if (label.Contains('/'))
            return target.Replace('\\', '/').EndsWith("/" + label, StringComparison.Ordinal)
                ? null : "a path label must name the linked file";
        if (!Patterns.DottedName.IsMatch(label))
            return "the label is neither a declaration name, a quoted string nor a path";
        return target.EndsWith(".lean", StringComparison.Ordinal) ? LeanProblem(label, source)
            : CSharpProblem(label, source);
    }

    // A Lean declaration of the full dotted name, or of its last component inside the namespace prefix.
    static string? LeanProblem(string label, DeclarationSource source)
    {
        if (EndsWithName(source.Declarations, label)) return null;
        var split = label.LastIndexOf('.');
        return split > 0 && EndsWithName(source.Declarations, label[(split + 1)..]) &&
            EndsWithName(source.Namespaces, label[..split]) ? null : "no Lean declaration has this name";
    }

    // `Type`, `Member` or `Type.Member`: the type must be declared, and the member declared with a return type.
    static string? CSharpProblem(string label, DeclarationSource source)
    {
        var parts = label.Split('.');
        if (parts.Length > 2) return "a C# reference must be `Type`, `Member` or `Type.Member`";
        if (parts.Length == 2 && !source.Types.Contains(parts[0])) return $"no C# type `{parts[0]}` is declared";
        var member = parts[^1];
        if (parts.Length == 1 && source.Types.Contains(member)) return null;
        return source.Members.Contains(member) ? null : $"no C# member `{member}` is declared";
    }

    // Whether some declared name is `name` or ends with `.name`.
    static bool EndsWithName(HashSet<string> names, string name) =>
        names.Any(declared => declared == name || declared.EndsWith("." + name, StringComparison.Ordinal));
}

/// <summary>One documented source file and every name it declares, scanned once however many links cite it.</summary>
sealed record DeclarationSource(string Text, HashSet<string> Declarations, HashSet<string> Namespaces,
    HashSet<string> Types, HashSet<string> Members)
{
    static readonly string[] Statements =
        ["return", "new", "throw", "await", "else", "case", "yield", "in", "is", "not", "and", "or"];

    internal static DeclarationSource Read(string path)
    {
        var text = File.ReadAllText(path);
        var code = path.EndsWith(".lean", StringComparison.Ordinal) ? LeanSource.Code(text) : text;
        return new(text,
            Names(Patterns.LeanDeclaration.Matches(code)),
            Names(Patterns.LeanNamespace.Matches(code)),
            Names(Patterns.CSharpType.Matches(text)),
            Names(Patterns.CSharpMember.Matches(text).Where(declaration =>
                !Statements.Contains(declaration.Groups["prefix"].Value.TrimEnd().Split(' ', '\t')[^1],
                    StringComparer.Ordinal))));
    }

    static HashSet<string> Names(IEnumerable<Match> matches) =>
        matches.Select(match => match.Groups["name"].Value).ToHashSet(StringComparer.Ordinal);
}

static partial class Patterns
{
    [GeneratedRegex(@"^<!--\s*audience:\s*(?<value>[\w-]+)\s*-->\s*$")]
    internal static partial Regex Audience { get; }

    [GeneratedRegex(@"^(?<indent>[ \t]*)(?<fence>`{3,}|~{3,})(?<info>[^`]*)$")]
    internal static partial Regex Fence { get; }

    [GeneratedRegex(@"\[(?:[^\[\]]|\[[^\]]*\])*\]\((?<target>[^)\s]+)\)")]
    internal static partial Regex AnyLink { get; }

    [GeneratedRegex(@"^#{1,6}[ \t]+(?<text>.*?)[ \t#]*$")]
    internal static partial Regex Heading { get; }

    [GeneratedRegex(@"^\|\s*`(?<name>[^`]+)`\s*\|")]
    internal static partial Regex SuiteRow { get; }

    [GeneratedRegex(@"[^\w\- ]")]
    internal static partial Regex AnchorPunctuation { get; }

    [GeneratedRegex(@"<a\s+(?:id|name)=""(?<name>[^""]+)""")]
    internal static partial Regex ExplicitAnchor { get; }

    [GeneratedRegex(@"\A\[`(?<label>[^`\]]+)`\]\(")]
    internal static partial Regex NamedLink { get; }

    [GeneratedRegex(@"\[[^\]]*\.(?:lean|cs):\d[^\]]*\]\(|\]\([^)\s]*\.(?:lean|cs)#L\d")]
    internal static partial Regex LineCitation { get; }

    [GeneratedRegex(@"`(?<span>[^`\n]+)`")]
    internal static partial Regex CodeSpan { get; }

    // A repository path whose existence a reader relies on; build outputs and patterns are not paths.
    [GeneratedRegex(@"\A(?:CIL|Examples|Tests|scripts|docs|skills|Extractor)/" +
        @"(?!(?:.*/)?(?:bin|obj)/)[\w.-]+(?:/[\w.-]+)*/?\z")]
    internal static partial Regex RepositoryPath { get; }

    [GeneratedRegex(@"\ATests\.[A-Z]\w*")]
    internal static partial Regex TestModule { get; }

    [GeneratedRegex(@"\A(?:bind|cil)_\w+")]
    internal static partial Regex CommandSpan { get; }

    [GeneratedRegex(@"(?<![\w.'])(?:bind|cil)_\w+")]
    internal static partial Regex Command { get; }

    [GeneratedRegex(@"(?:""|register_simp_attr\s+|register_label_attr\s+)(?<name>(?:bind|cil)_\w+)")]
    internal static partial Regex DeclaredCommand { get; }

    [GeneratedRegex(@"^\s*import\s+(?<module>[\w.]+)\s*$")]
    internal static partial Regex Import { get; }

    [GeneratedRegex(@"\bExtracted(?:Symbols)?\.\w")]
    internal static partial Regex Extraction { get; }

    [GeneratedRegex(@"(?<![\w.'])CIL(?:\.[A-Za-z_][\w'!?]*)+")]
    internal static partial Regex LibraryName { get; }

    // Lean lemma names join a camelCase head to snake_case words (`writeIndexed_readback`).
    // The head may end in `?` or `!`, as in `decodedProgram?_eq_some`.
    // .NET accessor and operator names (`get_Item`, `op_Equality`) capitalise after the underscore.
    [GeneratedRegex(@"\A[a-z][A-Za-z0-9']*[!?]?(?:_[a-z0-9][A-Za-z0-9']*)+[!?]?\z")]
    internal static partial Regex SnakeName { get; }

    [GeneratedRegex(@"\A[A-Z][\w']*(?:\.[A-Za-z_][\w'!?]*)+\z")]
    internal static partial Regex CapitalDottedName { get; }

    [GeneratedRegex(@"\bhave\s+(?<name>[A-Za-z_][\w']*)\s*:")]
    internal static partial Regex Have { get; }

    // The opening bracket of a simp-family lemma list, after any `only` and configuration.
    [GeneratedRegex(@"(?<![\w.'])(?:simp|simpa|simp_all|dsimp)(?:[ \t]+only)?(?:[ \t]+\([^)\n]*\))*[ \t]*\[")]
    internal static partial Regex SimpList { get; }

    [GeneratedRegex(@"(?<![\w.'])[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*")]
    internal static partial Regex SimpName { get; }

    [GeneratedRegex(@"^[ \t]*(?:(?:private|protected)\s+)*(?:theorem|lemma)\s+(?<name>[\w'.]*[\w'])")]
    internal static partial Regex Theorem { get; }

    [GeneratedRegex(@"^#print axioms\s+(?<name>[\w'.]*[\w'])\s*$")]
    internal static partial Regex PrintAxioms { get; }

    [GeneratedRegex(
        @"^(?<path>.+?):(?<line>\d+):(?<column>\d+): (?<severity>error|warning|info)(?:\([^)]*\))?: ?(?<message>.*)$")]
    internal static partial Regex Diagnostic { get; }

    [GeneratedRegex(@"\A[A-Za-z_][\w'!?]*(\.[A-Za-z_][\w'!?]*)*\z")]
    internal static partial Regex DottedName { get; }

    [GeneratedRegex(@"\b[0-9a-f]{64}\b")]
    internal static partial Regex Sha256 { get; }

    // `Proof.lean:15:0`, as Lean and the tool cite a place in a source file.
    [GeneratedRegex(@"(?<file>\.(?:lean|cs)):\d+:\d+")]
    internal static partial Regex SourcePosition { get; }

    [GeneratedRegex(@"(?m)^[ \t]*(?:@\[[^\]\n]*\]\s*)?" +
        @"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*" +
        @"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque|macro|syntax|elab)\s+" +
        @"(?<name>[\w'.!?]*[\w'!?])")]
    internal static partial Regex LeanDeclaration { get; }

    [GeneratedRegex(@"(?m)^namespace\s+(?<name>[\w'.]*[\w'])\s*$")]
    internal static partial Regex LeanNamespace { get; }

    [GeneratedRegex(@"\b(?:class|struct|record|interface|enum)\s+(?<name>\w+)\b")]
    internal static partial Regex CSharpType { get; }

    [GeneratedRegex(@"(?m)^[ \t]*(?<prefix>(?:[\w<>\[\],.?]+[ \t]+)+)(?<name>\w+)[ \t]*(?:<[^>\n]*>)?[ \t]*\(")]
    internal static partial Regex CSharpMember { get; }
}
