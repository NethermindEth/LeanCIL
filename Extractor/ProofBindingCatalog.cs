using System.Text;
using System.Text.Json;
using System.Text.Json.Serialization;
using System.Text.RegularExpressions;
using LeanCIL;
using Nethermind.LeanCIL;

partial class Program
{
    /// <summary>
    /// A template binding value: either a string (for `@NAME@`) or a list of object bindings (for
    /// `@for NAME@ ... @end for@`).
    /// </summary>
    [JsonConverter(typeof(TemplateValueConverter))]
    internal abstract record TemplateValue
    {
        internal sealed record Text(string Value) : TemplateValue;
        internal sealed record Items(IReadOnlyList<Dictionary<string, TemplateValue>> Entries) : TemplateValue;
    }

    /// <summary>Reads and writes `TemplateValue` as a JSON string or an array of JSON objects.</summary>
    sealed class TemplateValueConverter : JsonConverter<TemplateValue>
    {
        public override TemplateValue Read(ref Utf8JsonReader reader, Type typeToConvert,
            JsonSerializerOptions options)
        {
            if (reader.TokenType == JsonTokenType.String)
                return new TemplateValue.Text(reader.GetString()!);
            if (reader.TokenType != JsonTokenType.StartArray)
                throw new JsonException("Template values must be strings or arrays of objects.");
            var entries = new List<Dictionary<string, TemplateValue>>();
            while (reader.Read() && reader.TokenType != JsonTokenType.EndArray)
            {
                if (reader.TokenType != JsonTokenType.StartObject)
                    throw new JsonException("Template list entries must be JSON objects.");
                var entry = new Dictionary<string, TemplateValue>(StringComparer.Ordinal);
                while (reader.Read() && reader.TokenType != JsonTokenType.EndObject)
                {
                    if (reader.TokenType != JsonTokenType.PropertyName)
                        throw new JsonException("Expected a property name in a template list entry.");
                    var key = reader.GetString()!;
                    if (!reader.Read())
                        throw new JsonException("Unexpected end of JSON in a template list entry.");
                    if (!entry.TryAdd(key, Read(ref reader, typeToConvert, options)))
                        throw new JsonException($"Duplicate key {key} in a template list entry.");
                }
                entries.Add(entry);
            }
            return new TemplateValue.Items(entries);
        }

        public override void Write(Utf8JsonWriter writer, TemplateValue value, JsonSerializerOptions options)
        {
            switch (value)
            {
                case TemplateValue.Text text:
                    writer.WriteStringValue(text.Value);
                    break;
                case TemplateValue.Items items:
                    writer.WriteStartArray();
                    foreach (var entry in items.Entries)
                    {
                        writer.WriteStartObject();
                        foreach (var (key, itemValue) in entry.OrderBy(pair => pair.Key, StringComparer.Ordinal))
                        {
                            writer.WritePropertyName(key);
                            Write(writer, itemValue, options);
                        }
                        writer.WriteEndObject();
                    }
                    writer.WriteEndArray();
                    break;
                default:
                    throw new JsonException("Unsupported template value kind.");
            }
        }
    }

    sealed record CatalogFile(int schema, string generatedRoot, CatalogFamily[] families);
    sealed record CatalogFamily(string template, CatalogGatePattern gate,
        Dictionary<string, TemplateValue>[][]? dimensions = null, Dictionary<string, string>[]? exclude = null,
        Dictionary<string, TemplateValue>[]? rows = null, CatalogAssign[]? assign = null,
        Dictionary<string, string>[]? handwritten = null);
    sealed record CatalogAssign(Dictionary<string, string> match, Dictionary<string, TemplateValue> set);
    sealed record CatalogGatePattern(string name, string method, string[] profiles, string proof, string theorem,
        ContractPin? expectedContract = null, GateVariant[]? variants = null);

    /// <summary>
    /// A gate that a binding catalog row yields. `Proof` is absolute. `Inputs` are the catalog and the family
    /// template the gate comes from, so a change to either selects it.
    /// </summary>
    internal sealed record CatalogGate(string Name, string Method, string[] Profiles, string Proof, string Theorem,
        string[] Inputs, ContractPin? ExpectedContract, GateVariant[]? Variants);

    /// <summary>
    /// A loaded binding catalog: its gates, and the exact text of each source it generates under
    /// `GeneratedRoot`, by absolute path. Generation establishes no theorem; each source is verified like any other.
    /// </summary>
    internal sealed record BindingCatalog(string Path, string GeneratedRoot, CatalogGate[] Gates,
        SortedDictionary<string, string> Sources);

    /// <summary>A combination of a family's variables, and the proof and theorem that replace its generated ones.
    /// </summary>
    sealed class CatalogRow(Dictionary<string, TemplateValue> values)
    {
        internal Dictionary<string, TemplateValue> Values { get; } = values;
        internal (string Proof, string Theorem)? Handwritten;
        internal string Shown => JsonSerializer.Serialize(new SortedDictionary<string, TemplateValue>(Values,
            StringComparer.Ordinal));
    }

    /// <summary>Parsed node of a template string: literal text, `@NAME@`, or `@for NAME ...@ ... @end for@`.</summary>
    abstract record TemplateNode
    {
        internal sealed record Literal(string Text) : TemplateNode;
        internal sealed record Placeholder(string Name) : TemplateNode;
        internal sealed record Loop(string Name, string Separator, List<TemplateNode> Body) : TemplateNode;
    }

    /// <summary>Tracks which root and per-list-entry template keys were referenced during expansion.</summary>
    sealed class TemplateUsage
    {
        internal HashSet<string> Root { get; } = new(StringComparer.Ordinal);
        internal Dictionary<Dictionary<string, TemplateValue>, HashSet<string>> Items { get; } =
            new(ReferenceEqualityComparer.Instance);

        internal void Mark(IReadOnlyDictionary<string, TemplateValue> scope, string name, bool isRoot)
        {
            if (isRoot) Root.Add(name);
            else if (scope is Dictionary<string, TemplateValue> item)
                (Items.TryGetValue(item, out var keys) ? keys : Items[item] = new(StringComparer.Ordinal)).Add(name);
        }
    }

    internal const string BindingsUsage = "Usage: leancil bindings catalog.json [--check]";

    // A handwritten entry gives these besides the variables it matches, so no variable may take their names.
    static readonly string[] HandwrittenKeys = ["proof", "theorem"];

    /// <summary>
    /// Writes the sources of a binding catalog, or with `--check` reports each missing or differing source and each
    /// `.lean` file under its `generatedRoot` that no row produces, without writing anything.
    /// </summary>
    internal static int RunBindings(string[] args)
    {
        var (path, check) = args switch
        {
            [var file] when !file.StartsWith("--", StringComparison.Ordinal) => (file, false),
            [var file, "--check"] => (file, true),
            _ => throw new ArgumentException(BindingsUsage)
        };
        var catalog = LoadBindingCatalog(Path.GetFullPath(path));
        var (written, problems) = MaterializeBindings(catalog, check);
        foreach (var problem in problems) Console.WriteLine((check ? "FAIL " : "WARNING ") + problem);
        if (check)
            Console.WriteLine(problems.Count == 0
                ? $"Bindings: {catalog.Sources.Count} generated sources of {catalog.Gates.Length} gates match."
                : $"Bindings: {problems.Count} problems in {CliPaths.Display(catalog.GeneratedRoot)}.");
        else
            Console.WriteLine($"Bindings: wrote {written} of {catalog.Sources.Count} generated sources for " +
                $"{catalog.Gates.Length} gates.");
        return check && problems.Count > 0 ? 1 : 0;
    }

    /// <summary>
    /// Writes each source of `catalog` whose bytes differ, or under `check` writes nothing and reports each missing
    /// or differing source. Both report `.lean` files under the generated root that no row produces.
    /// </summary>
    static (int Written, List<string> Problems) MaterializeBindings(BindingCatalog catalog, bool check)
    {
        var problems = new List<string>();
        var written = 0;
        foreach (var (path, source) in catalog.Sources)
        {
            ProofBindingCatalog.CheckLinks(catalog.GeneratedRoot, path);
            var bytes = new UTF8Encoding(false).GetBytes(source);
            var exists = File.Exists(path);
            if (exists && File.ReadAllBytes(path).AsSpan().SequenceEqual(bytes)) continue;
            if (check)
            {
                problems.Add((exists ? "Generated source differs: " : "Generated source missing: ") +
                    CliPaths.Display(path));
                continue;
            }
            Directory.CreateDirectory(Path.GetDirectoryName(path)!);
            File.WriteAllBytes(path, bytes);
            written++;
        }
        var comparer = OperatingSystem.IsWindows() ? StringComparer.OrdinalIgnoreCase : StringComparer.Ordinal;
        var produced = new HashSet<string>(catalog.Sources.Keys, comparer);
        if (Directory.Exists(catalog.GeneratedRoot))
            problems.AddRange(Directory.EnumerateFiles(catalog.GeneratedRoot, "*.lean", SearchOption.AllDirectories)
                .Where(path => !produced.Contains(Path.GetFullPath(path))).Order(StringComparer.Ordinal)
                .Select(path => "No catalog row produces " + CliPaths.Display(path)));
        return (written, problems);
    }

    /// <summary>
    /// Reads the catalog at `path` and expands every family into its gates and generated sources. Paths in the
    /// catalog are relative to its directory, and generated proof paths to its `generatedRoot`. Nothing is written.
    /// </summary>
    internal static BindingCatalog LoadBindingCatalog(string path)
    {
        var directory = Path.GetDirectoryName(path)!;
        var shown = CliPaths.Display(path);
        CatalogFile? file;
        try { file = JsonSerializer.Deserialize<CatalogFile>(File.ReadAllText(path), GateManifestJson); }
        catch (JsonException error)
        {
            throw new InvalidDataException($"Invalid binding catalog {shown}: {error.Message}");
        }
        if (file is null || file.schema != 1 || file.families is not { Length: > 0 } || file.families.Contains(null))
            throw new InvalidDataException($"Binding catalog {shown}: expected schema 1, generatedRoot and families.");
        CheckRelativeDirectory("generatedRoot of " + shown, file.generatedRoot);
        var generatedRoot = Path.GetFullPath(file.generatedRoot, directory);
        var gates = new List<CatalogGate>();
        var sources = new SortedDictionary<string, string>(StringComparer.Ordinal);
        var spellings = new Dictionary<string, string>(StringComparer.OrdinalIgnoreCase);
        for (var index = 0; index < file.families.Length; index++)
            ExpandFamily($"{shown} family {index + 1}", file.families[index], path, directory, generatedRoot, gates,
                sources, spellings);
        var names = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        foreach (var gate in gates)
        {
            if (!SafeGateName(gate.Name))
                throw new InvalidDataException($"Binding catalog {shown} yields gate name {gate.Name}, which is " +
                    "not made of letters, digits, _, . and -.");
            if (!names.Add(gate.Name))
                throw new InvalidDataException($"Binding catalog {shown} yields gate {gate.Name} twice.");
        }
        return new(path, generatedRoot, [.. gates], sources);
    }

    /// <summary>Validates that every key in `value` (recursively across list entries) is an identifier.</summary>
    internal static void ValidateTemplateValue(string owner, string kind, string name, TemplateValue? value,
        bool allowReserved = false)
    {
        if (value is null || !SimpleIdentifierPattern.IsMatch(name) ||
            (!allowReserved && HandwrittenKeys.Contains(name)))
            throw new InvalidDataException($"{owner}: {kind} variable {name} needs an identifier name, " +
                "other than proof or theorem, and a string or list-of-objects value.");
        if (value is TemplateValue.Items items)
            foreach (var entry in items.Entries)
                foreach (var (key, itemValue) in entry)
                    ValidateTemplateValue(owner, kind + " item", key, itemValue, allowReserved: true);
    }

    /// <summary>
    /// Adds the gates and sources of `family`: the product of its dimensions without the excluded rows, then its
    /// explicit rows, then each handwritten entry that matches no row, with every assign applied to every row.
    /// </summary>
    static void ExpandFamily(string owner, CatalogFamily family, string catalog, string directory,
        string generatedRoot, List<CatalogGate> gates, SortedDictionary<string, string> sources,
        Dictionary<string, string> spellings)
    {
        var pattern = family.gate;
        if (string.IsNullOrWhiteSpace(family.template) || pattern is null ||
            new[] { pattern.name, pattern.method, pattern.proof, pattern.theorem }.Any(string.IsNullOrWhiteSpace) ||
            pattern.profiles is not { Length: > 0 } || pattern.profiles.Any(string.IsNullOrWhiteSpace))
            throw new InvalidDataException(owner + ": expected a template and a gate with name, method, " +
                "profiles, proof and theorem.");
        var templatePath = Path.GetFullPath(family.template, directory);
        if (!File.Exists(templatePath))
            throw new InvalidDataException(owner + ": template not found: " + CliPaths.Display(templatePath));
        var template = File.ReadAllText(templatePath);
        Dictionary<string, TemplateValue> TemplateVariables(string kind, Dictionary<string, TemplateValue>? values)
        {
            if (values is null) throw new InvalidDataException($"{owner}: a {kind} is null.");
            foreach (var (name, value) in values) ValidateTemplateValue(owner, kind, name, value);
            return new(values, StringComparer.Ordinal);
        }
        Dictionary<string, string> ScalarVariables(string kind, Dictionary<string, string>? values,
            bool handwritten = false)
        {
            if (values is null) throw new InvalidDataException($"{owner}: a {kind} is null.");
            foreach (var (name, value) in values)
                if (value is null || !SimpleIdentifierPattern.IsMatch(name) ||
                    (!handwritten && HandwrittenKeys.Contains(name)))
                    throw new InvalidDataException($"{owner}: {kind} variable {name} needs an identifier name, " +
                        "other than proof or theorem, and a string value.");
            return new(values, StringComparer.Ordinal);
        }
        static bool Matches(Dictionary<string, TemplateValue> row, IReadOnlyDictionary<string, string> match) =>
            match.All(pair => row.TryGetValue(pair.Key, out var value) &&
                value is TemplateValue.Text text && text.Value == pair.Value);

        var rows = new List<CatalogRow>();
        if (family.dimensions is { Length: > 0 } dimensions)
        {
            List<Dictionary<string, TemplateValue>> product = [new(StringComparer.Ordinal)];
            foreach (var dimension in dimensions)
            {
                if (dimension is not { Length: > 0 })
                    throw new InvalidDataException(owner + ": a dimension lists no values.");
                product = [.. product.SelectMany(partial => dimension.Select(entry =>
                {
                    var merged = new Dictionary<string, TemplateValue>(partial, StringComparer.Ordinal);
                    foreach (var (name, value) in TemplateVariables("dimension", entry))
                        if (!merged.TryAdd(name, value))
                            throw new InvalidDataException($"{owner}: variable {name} is given by two dimensions.");
                    return merged;
                }))];
            }
            var excludes = (family.exclude ?? []).Select(entry => ScalarVariables("exclude", entry)).ToArray();
            foreach (var exclude in excludes)
                if (exclude.Count == 0 || !product.Any(row => Matches(row, exclude)))
                    throw new InvalidDataException($"{owner}: exclude {JsonSerializer.Serialize(exclude)} matches " +
                        "no row of the product.");
            rows.AddRange(product.Where(row => !excludes.Any(exclude => Matches(row, exclude)))
                .Select(row => new CatalogRow(row)));
        }
        else if (family.exclude is { Length: > 0 })
            throw new InvalidDataException(owner + ": exclude needs dimensions.");
        rows.AddRange((family.rows ?? []).Select(row => new CatalogRow(TemplateVariables("row", row))));

        var assigns = (family.assign ?? []).Select(assign => assign is null ? throw new InvalidDataException(
            owner + ": an assign is null.") : (Match: ScalarVariables("assign match", assign.match),
            Set: TemplateVariables("assign set", assign.set))).ToArray();
        var assigned = new bool[assigns.Length];
        void Assign(CatalogRow row)
        {
            for (var index = 0; index < assigns.Length; index++)
            {
                if (!Matches(row.Values, assigns[index].Match)) continue;
                assigned[index] = true;
                foreach (var (name, value) in assigns[index].Set)
                    if (!row.Values.TryAdd(name, value))
                        throw new InvalidDataException($"{owner}: variable {name} of row {row.Shown} is set twice.");
            }
        }
        foreach (var row in rows) Assign(row);
        foreach (var entry in family.handwritten ?? [])
        {
            var values = ScalarVariables("handwritten", entry, handwritten: true);
            if (!values.Remove("proof", out var proof) || !values.Remove("theorem", out var theorem) ||
                string.IsNullOrWhiteSpace(proof) || string.IsNullOrWhiteSpace(theorem) || values.Count == 0)
                throw new InvalidDataException(owner + ": a handwritten entry gives variables, a proof and a theorem.");
            var matching = rows.Where(row => Matches(row.Values, values)).ToList();
            if (matching.Count == 0)
            {
                var own = new CatalogRow(values.ToDictionary(pair => pair.Key,
                    pair => (TemplateValue)new TemplateValue.Text(pair.Value), StringComparer.Ordinal));
                Assign(own);
                rows.Add(own);
                matching.Add(own);
            }
            foreach (var row in matching)
            {
                if (row.Handwritten is not null)
                    throw new InvalidDataException($"{owner}: two handwritten entries match row {row.Shown}.");
                row.Handwritten = (proof, theorem);
            }
        }
        for (var index = 0; index < assigns.Length; index++)
            if (!assigned[index])
                Console.Error.WriteLine($"WARNING {owner}: assign " +
                    $"{JsonSerializer.Serialize(assigns[index].Match)} matches no row.");
        if (rows.Count == 0) throw new InvalidDataException(owner + ": the family has no rows.");

        var pin = pattern.expectedContract;
        if (pin is not null && (string.IsNullOrWhiteSpace(pin.constant) || string.IsNullOrWhiteSpace(pin.sha256)))
            throw new InvalidDataException($"{owner}: expectedContract requires constant and sha256.");
        if (pin?.witness is { } witness && string.IsNullOrWhiteSpace(witness.theorem))
            throw new InvalidDataException($"{owner}: an execution witness requires a theorem.");
        string[] patterns = [pattern.name, pattern.method, .. pattern.profiles, pattern.proof, pattern.theorem,
            .. pin is null ? Array.Empty<string>() : [pin.constant, pin.sha256],
            .. pin?.witness is { } requested ? new[] { requested.theorem } : []];
        var assignMatchKeys = assigns.SelectMany(assign => assign.Match.Keys).ToHashSet(StringComparer.Ordinal);
        var directReferenced = patterns.Prepend(template).SelectMany(TemplateReferences)
            .Concat(assignMatchKeys).ToHashSet(StringComparer.Ordinal);
        var templates = new ParsedTemplates();
        foreach (var row in rows)
        {
            var usage = new TemplateUsage();
            foreach (var key in assignMatchKeys)
                if (row.Values.ContainsKey(key)) usage.Root.Add(key);
            string Fill(string text, string what)
            {
                try { return Substitute(text, row.Values, usage, templates); }
                catch (InvalidDataException error)
                {
                    throw new InvalidDataException($"{owner}: row {row.Shown} cannot fill the {what}: {error.Message}");
                }
            }
            var name = Fill(pattern.name, "gate name");
            var expected = pin is null ? null : new ContractPin(Fill(pin.constant, "contract constant"),
                Fill(pin.sha256, "contract digest"), pin.witness is not { } proofOfExecution ? null :
                    proofOfExecution with { theorem = Fill(proofOfExecution.theorem, "execution witness") });
            ValidateContractPin(name, expected, pattern.variants);
            var method = Fill(pattern.method, "method");
            var profiles = pattern.profiles.Select(profile => Fill(profile, "profile")).ToArray();
            string proof, theorem;
            if (row.Handwritten is { } handwritten)
            {
                // Handwritten rows skip the template and proof/theorem patterns, so validate variables statically.
                var referenced = CollectStaticReferenced(directReferenced, row.Values);
                if (row.Values.Keys.FirstOrDefault(key => !referenced.Contains(key)) is { } unused)
                    throw new InvalidDataException($"{owner}: variable {unused} of row {row.Shown} is used by no " +
                        "placeholder of the template or the gate, and by no assign.");
                (proof, theorem) = (Path.GetFullPath(handwritten.Proof, directory), handwritten.Theorem);
                if (Path.GetExtension(proof) != ".lean" || Under(proof, generatedRoot))
                    throw new InvalidDataException($"{owner}: handwritten proof {handwritten.Proof} must be a .lean " +
                        "file outside generatedRoot.");
            }
            else
            {
                var relative = Fill(pattern.proof, "proof path");
                ProofBindingCatalog.CheckPath(relative);
                proof = Path.GetFullPath(Path.Combine(generatedRoot, relative));
                theorem = Fill(pattern.theorem, "theorem");
                var source = Fill(template, "template").ReplaceLineEndings("\n");
                var unusedKeys = FindUnusedKeys(row.Values, usage);
                if (unusedKeys.Count > 0)
                    throw new InvalidDataException($"{owner}: variable {unusedKeys[0]} of row {row.Shown} is used by " +
                        "no placeholder of the template or the gate, and by no assign.");
                if (spellings.TryGetValue(proof, out var spelled) && spelled != proof)
                    throw new InvalidDataException($"{owner}: generated paths {spelled} and {proof} differ only " +
                        "in case.");
                if (sources.TryGetValue(proof, out var existing) && existing != source)
                    throw new InvalidDataException($"{owner}: rows generate different sources at {relative}.");
                (spellings[proof], sources[proof]) = (proof, source);
            }
            gates.Add(new(name, method, profiles, proof, theorem, [catalog, templatePath], expected, pattern.variants));
        }
    }

    /// <summary>Rejects a path that is not relative and made of `/`-separated names.</summary>
    static void CheckRelativeDirectory(string owner, string? path)
    {
        if (string.IsNullOrWhiteSpace(path) || Path.IsPathRooted(path) || path.Contains(':') ||
            path.Contains('\\') || path.Split('/').Any(part => part is "" or "." or ".." ||
                part.IndexOfAny(Path.GetInvalidFileNameChars()) >= 0))
            throw new InvalidDataException(owner + " must be a relative path of `/`-separated names.");
    }

    /// <summary>
    /// `template` with each `@NAME@` and `@for NAME ...@ ... @end for@` recursively expanded from `values` and LF
    /// line endings; nothing else changes. A missing placeholder, type mismatch, malformed loop, cyclic reference, or
    /// unused value (at top level or inside a list entry) is an error.
    /// </summary>
    static string Instantiate(string template, IReadOnlyDictionary<string, TemplateValue> values)
    {
        var usage = new TemplateUsage();
        var text = Substitute(template, values, usage, new());
        var unused = FindUnusedKeys(values, usage);
        if (unused.Count > 0)
            throw new InvalidDataException("Template values no placeholder uses: " + string.Join(", ", unused));
        return text.ReplaceLineEndings("\n");
    }

    /// <summary>
    /// `text` with each `@NAME@` and `@for NAME ...@ ... @end for@` recursively expanded from `values`, recording
    /// every referenced root and list-entry key in `usage`.
    /// </summary>
    static string Substitute(string text, IReadOnlyDictionary<string, TemplateValue> values,
        TemplateUsage usage, ParsedTemplates templates)
    {
        var missing = new SortedSet<string>(StringComparer.Ordinal);
        var active = new HashSet<(int ScopeIndex, string Name)>();
        var scopes = new List<IReadOnlyDictionary<string, TemplateValue>> { values };

        (int ScopeIndex, IReadOnlyDictionary<string, TemplateValue> Scope, TemplateValue Value)? Lookup(string name)
        {
            for (var index = scopes.Count - 1; index >= 0; index--)
                if (scopes[index].TryGetValue(name, out var value))
                    return (index, scopes[index], value);
            return null;
        }

        void MarkStatic(List<TemplateNode> nodes)
        {
            foreach (var node in nodes)
            {
                switch (node)
                {
                    case TemplateNode.Placeholder placeholder:
                        MarkNameStatic(placeholder.Name);
                        break;
                    case TemplateNode.Loop loop:
                        MarkNameStatic(loop.Name);
                        MarkStatic(loop.Body);
                        break;
                }
            }
        }

        void MarkNameStatic(string name)
        {
            if (Lookup(name) is not { } found) return;
            usage.Mark(found.Scope, name, found.ScopeIndex == 0);
            var key = (found.ScopeIndex, name);
            if (!active.Add(key)) return;
            try
            {
                if (found.Value is TemplateValue.Text textValue)
                    MarkStatic(templates.Nodes(textValue.Value));
            }
            finally { active.Remove(key); }
        }

        void ExpandNodes(List<TemplateNode> nodes, StringBuilder output)
        {
            foreach (var node in nodes)
            {
                switch (node)
                {
                    case TemplateNode.Literal literal:
                        output.Append(literal.Text);
                        break;
                    case TemplateNode.Placeholder placeholder:
                        if (Lookup(placeholder.Name) is not { } found)
                        {
                            missing.Add(placeholder.Name);
                            break;
                        }
                        if (found.Value is not TemplateValue.Text textValue)
                            throw new InvalidDataException(
                                $"Template placeholder @{placeholder.Name}@ expects a string value, not a list.");
                        var key = (found.ScopeIndex, placeholder.Name);
                        if (!active.Add(key))
                            throw new InvalidDataException(
                                $"Cyclic template placeholder reference: @{placeholder.Name}@.");
                        usage.Mark(found.Scope, placeholder.Name, found.ScopeIndex == 0);
                        try { ExpandNodes(templates.Nodes(textValue.Value), output); }
                        finally { active.Remove(key); }
                        break;
                    case TemplateNode.Loop loop:
                        if (Lookup(loop.Name) is not { } loopFound)
                        {
                            missing.Add(loop.Name);
                            break;
                        }
                        if (loopFound.Value is not TemplateValue.Items items)
                            throw new InvalidDataException(
                                $"Template loop @for {loop.Name}@ expects a list of objects, not a string.");
                        var loopKey = (loopFound.ScopeIndex, loop.Name);
                        if (!active.Add(loopKey))
                            throw new InvalidDataException(
                                $"Cyclic template placeholder reference: @for {loop.Name}@.");
                        usage.Mark(loopFound.Scope, loop.Name, loopFound.ScopeIndex == 0);
                        try
                        {
                            if (items.Entries.Count == 0)
                            {
                                // Mark outer variables used inside an empty loop so empty-list rows stay valid.
                                MarkStatic(loop.Body);
                            }
                            else
                            {
                                for (var index = 0; index < items.Entries.Count; index++)
                                {
                                    if (index > 0 && loop.Separator.Length > 0) output.Append(loop.Separator);
                                    scopes.Add(items.Entries[index]);
                                    try { ExpandNodes(loop.Body, output); }
                                    finally { scopes.RemoveAt(scopes.Count - 1); }
                                }
                            }
                        }
                        finally { active.Remove(loopKey); }
                        break;
                }
            }
        }

        var result = new StringBuilder(text.Length);
        ExpandNodes(templates.Nodes(text), result);
        if (missing.Count > 0)
            throw new InvalidDataException("Template placeholders without a value: " + string.Join(", ", missing));
        return result.ToString();
    }

    /// <summary>The nodes of each text parsed so far. The rows of a family expand the same texts.</summary>
    sealed class ParsedTemplates
    {
        readonly Dictionary<string, List<TemplateNode>> parsed = new(StringComparer.Ordinal);

        internal List<TemplateNode> Nodes(string text)
        {
            if (!parsed.TryGetValue(text, out var nodes)) parsed.Add(text, nodes = ParseTemplate(text));
            return nodes;
        }
    }

    /// <summary>
    /// Parses `text` into literals, `@NAME@` placeholders and nested `@for NAME [sep "..."]@ ... @end for@` loops.
    /// A `@for` or `@end for@` that occupies a line alone (modulo spaces/tabs) consumes its whole line including the
    /// line break so multi-line loops leave no blank lines; inline directives strip nothing.
    /// </summary>
    static List<TemplateNode> ParseTemplate(string text)
    {
        var root = new List<TemplateNode>();
        var stack = new Stack<(string Name, string Separator, List<TemplateNode> Body)>();
        var current = root;
        var cursor = 0;

        static (int Start, int End) StandaloneSpan(string source, int matchStart, int matchEnd, int minStart)
        {
            var lineStart = matchStart;
            while (lineStart > 0 && source[lineStart - 1] is ' ' or '\t') lineStart--;
            var atLineStart = lineStart >= minStart && (lineStart == 0 || source[lineStart - 1] == '\n');
            if (!atLineStart) return (matchStart, matchEnd);
            var lineEnd = matchEnd;
            while (lineEnd < source.Length && source[lineEnd] is ' ' or '\t') lineEnd++;
            if (lineEnd == source.Length) return (lineStart, lineEnd);
            if (source[lineEnd] == '\n') return (lineStart, lineEnd + 1);
            if (source[lineEnd] == '\r' && lineEnd + 1 < source.Length && source[lineEnd + 1] == '\n')
                return (lineStart, lineEnd + 2);
            return (matchStart, matchEnd);
        }

        foreach (Match match in TemplateToken.Matches(text))
        {
            var token = match.Value;
            if (token == "@end for@")
            {
                if (stack.Count == 0)
                    throw new InvalidDataException("Unexpected @end for@ without a matching @for.");
                var (start, end) = StandaloneSpan(text, match.Index, match.Index + match.Length, cursor);
                if (start > cursor) current.Add(new TemplateNode.Literal(text[cursor..start]));
                cursor = end;
                var finished = stack.Pop();
                current = stack.Count == 0 ? root : stack.Peek().Body;
                current.Add(new TemplateNode.Loop(finished.Name, finished.Separator, finished.Body));
            }
            else if (token.StartsWith("@for", StringComparison.Ordinal) &&
                token.Length > 5 && char.IsWhiteSpace(token[4]))
            {
                var (name, separator) = ParseForDirective(token);
                var (start, end) = StandaloneSpan(text, match.Index, match.Index + match.Length, cursor);
                if (start > cursor) current.Add(new TemplateNode.Literal(text[cursor..start]));
                cursor = end;
                var body = new List<TemplateNode>();
                stack.Push((name, separator, body));
                current = body;
            }
            else
            {
                if (match.Index > cursor) current.Add(new TemplateNode.Literal(text[cursor..match.Index]));
                current.Add(new TemplateNode.Placeholder(match.Groups[1].Value));
                cursor = match.Index + match.Length;
            }
        }
        if (stack.Count > 0)
            throw new InvalidDataException($"Unclosed template loop: @for {stack.Peek().Name}@.");
        if (cursor < text.Length) current.Add(new TemplateNode.Literal(text[cursor..]));
        return root;
    }

    /// <summary>Parses `@for NAME@` or `@for NAME sep "TEXT"@` and unescapes its separator string.</summary>
    static (string Name, string Separator) ParseForDirective(string directive)
    {
        var match = ForDirective.Match(directive);
        if (!match.Success)
            throw new InvalidDataException($"Invalid template directive: {directive}.");
        var name = match.Groups[1].Value;
        if (!match.Groups[2].Success) return (name, "");
        var raw = match.Groups[2].Value;
        var unescaped = new StringBuilder(raw.Length);
        for (var index = 0; index < raw.Length; index++)
        {
            if (raw[index] != '\\')
            {
                unescaped.Append(raw[index]);
                continue;
            }
            if (++index >= raw.Length)
                throw new InvalidDataException($"Invalid escape in template directive: {directive}.");
            unescaped.Append(raw[index] switch
            {
                '"' => '"',
                '\\' => '\\',
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                var other => throw new InvalidDataException(
                    $"Invalid escape \\{other} in template directive: {directive}.")
            });
        }
        return (name, unescaped.ToString());
    }

    /// <summary>Collects unused root keys and unused keys inside referenced list entries, in sorted order.</summary>
    static List<string> FindUnusedKeys(IReadOnlyDictionary<string, TemplateValue> values, TemplateUsage usage)
    {
        var unused = new List<string>();
        void Visit(string prefix, IReadOnlyDictionary<string, TemplateValue> scope, ISet<string> usedKeys)
        {
            foreach (var (key, value) in scope.OrderBy(pair => pair.Key, StringComparer.Ordinal))
            {
                if (!usedKeys.Contains(key))
                {
                    unused.Add(prefix + key);
                    continue;
                }
                if (value is TemplateValue.Items items)
                    for (var index = 0; index < items.Entries.Count; index++)
                    {
                        var entry = items.Entries[index];
                        var entryUsed = usage.Items.TryGetValue(entry, out var set)
                            ? set : new HashSet<string>(StringComparer.Ordinal);
                        Visit($"{prefix}{key}[{index}].", entry, entryUsed);
                    }
            }
        }
        Visit("", values, usage.Root);
        return unused;
    }

    /// <summary>Statically expands referenced root variable names for handwritten rows.</summary>
    static HashSet<string> CollectStaticReferenced(HashSet<string> direct,
        IReadOnlyDictionary<string, TemplateValue> values)
    {
        var referenced = new HashSet<string>(direct, StringComparer.Ordinal);
        var pending = new Queue<string>(referenced.Where(values.ContainsKey));
        void EnqueueValue(TemplateValue value)
        {
            switch (value)
            {
                case TemplateValue.Text text:
                    foreach (var nested in TemplateReferences(text.Value))
                        if (referenced.Add(nested) && values.ContainsKey(nested))
                            pending.Enqueue(nested);
                    break;
                case TemplateValue.Items items:
                    foreach (var entry in items.Entries)
                        foreach (var itemValue in entry.Values)
                            EnqueueValue(itemValue);
                    break;
            }
        }
        while (pending.Count > 0) EnqueueValue(values[pending.Dequeue()]);
        return referenced;
    }

    /// <summary>All placeholder and `@for` variable names appearing in `text`.</summary>
    static IEnumerable<string> TemplateReferences(string text)
    {
        static IEnumerable<string> Walk(List<TemplateNode> nodes)
        {
            foreach (var node in nodes)
            {
                switch (node)
                {
                    case TemplateNode.Placeholder placeholder:
                        yield return placeholder.Name;
                        break;
                    case TemplateNode.Loop loop:
                        yield return loop.Name;
                        foreach (var inner in Walk(loop.Body)) yield return inner;
                        break;
                }
            }
        }
        return Walk(ParseTemplate(text));
    }

    [GeneratedRegex(@"\A[A-Za-z_][A-Za-z0-9_]*\z")]
    private static partial Regex SimpleIdentifierPattern { get; }

    [GeneratedRegex(@"@end for@|@for\s[^@\r\n]*@|@([A-Za-z_][A-Za-z0-9_]*)@")]
    private static partial Regex TemplateToken { get; }

    [GeneratedRegex(@"\A@for\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s+sep\s+""((?:[^""\\]|\\.)*)"")?\s*@\z")]
    private static partial Regex ForDirective { get; }
}

namespace LeanCIL
{
    /// <summary>Path checks for proof sources the tool generates.</summary>
    internal static class ProofBindingCatalog
    {
        /// <summary>Rejects a generated source path that is not a relative, `/`-separated `.lean` path.</summary>
        internal static void CheckPath(string path)
        {
            if (string.IsNullOrEmpty(path) || !path.EndsWith(".lean", StringComparison.Ordinal) ||
                path.Contains('\\') || path.Contains(':') || Path.IsPathRooted(path) ||
                path.Split('/').Any(part => part is "" or "." or ".." ||
                    part.IndexOfAny(Path.GetInvalidFileNameChars()) >= 0))
                throw new InvalidDataException("Expected a relative Lean source path: " + path);
        }

        /// <summary>Rejects a generated path under `root` that would be written through a link.</summary>
        internal static void CheckLinks(string root, string path)
        {
            for (string? current = path; current is not null; current = Path.GetDirectoryName(current))
            {
                if ((File.Exists(current) || Directory.Exists(current)) &&
                    (File.GetAttributes(current) & FileAttributes.ReparsePoint) != 0)
                    throw new InvalidDataException("Generated proof path contains a link: " + current);
                if (current == root) break;
            }
        }
    }
}
