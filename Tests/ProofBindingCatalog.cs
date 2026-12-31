#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Text.Json.Nodes;

// A catalog of three dimensions with an exclude, an explicit row, assigns and a handwritten entry. The
// template has CRLF endings, which generated sources must not keep.
var root = At("artifacts/ProofBindingCatalog-" + Guid.NewGuid().ToString("N"));
Directory.CreateDirectory(Path.Combine(root, "templates"));
File.WriteAllText(Path.Combine(root, "templates", "Binding.lean.in"),
    "-- @op@ at width @width@ under @family@\r\nimport Extracted\r\n" +
    "theorem Binding.@op@@width@ : 1 @symbol@ 0 = 1 @symbol@ 0 := by\r\n@tactic@\r\n");
var catalog = Path.Combine(root, "catalog.json");
var generated = Path.Combine(root, "proofs", "Bindings");
const string Baseline = """
    { "schema": 1, "generatedRoot": "proofs/Bindings", "families": [ {
      "template": "templates/Binding.lean.in",
      "dimensions": [
        [ { "op": "Add", "symbol": "+" }, { "op": "Sub", "symbol": "-" } ],
        [ { "width": "32" }, { "width": "64" } ],
        [ { "family": "scalar", "profile": "scalar" }, { "family": "vector", "profile": "x64-v3" } ] ],
      "exclude": [ { "op": "Sub", "width": "32" } ],
      "rows": [ { "op": "Mul", "symbol": "*", "width": "8", "family": "scalar", "profile": "scalar" } ],
      "assign": [ { "match": { "family": "scalar" }, "set": { "tactic": "  decide" } },
                  { "match": { "family": "vector" }, "set": { "tactic": "  rfl" } } ],
      "gate": { "name": "@op@@width@-@family@", "method": "Ops::@op@@width@", "profiles": [ "@profile@" ],
                "proof": "@op@@width@@family@.lean", "theorem": "Binding.@op@@width@" },
      "handwritten": [ { "op": "Add", "width": "64", "family": "scalar", "proof": "proofs/AddScalar.lean",
                         "theorem": "Hand.add" } ] } ] }
    """;
(int Code, string Output) Bindings(params string[] options)
{
    var result = Execute(["dotnet", ExtractorPath, "bindings", catalog, .. options]);
    return (result.Code, result.Output);
}
void Expect(bool holds, string message)
{
    if (!holds) throw new InvalidOperationException(message);
}
void Fails((int Code, string Output) result, string expected, string message) =>
    Expect(result.Code != 0 && result.Output.Contains(expected, StringComparison.Ordinal),
        message + ":\n" + result.Output);
string[] Sources() => [.. Directory.EnumerateFiles(generated, "*.lean", SearchOption.AllDirectories)
    .Select(Path.GetFileName).Order(StringComparer.Ordinal)!];
try
{
    File.WriteAllText(catalog, Baseline);
    Fails(Bindings("--check"), "Generated source missing", "Check mode accepted missing sources");
    Expect(!Directory.Exists(generated), "Check mode created the generated root");
    var written = Bindings();
    Expect(written.Code == 0 && written.Output.Contains("wrote 6 of 6 generated sources for 7 gates"),
        "The catalog did not write six sources for seven gates:\n" + written.Output);
    Expect(Sources().SequenceEqual(["Add32scalar.lean", "Add32vector.lean", "Add64vector.lean",
        "Mul8scalar.lean", "Sub64scalar.lean", "Sub64vector.lean"]),
        "Excluded, handwritten or explicit rows generated the wrong sources: " + string.Join(", ", Sources()));
    var bytes = File.ReadAllBytes(Path.Combine(generated, "Sub64vector.lean"));
    Expect(bytes.AsSpan().SequenceEqual("-- Sub at width 64 under vector\nimport Extracted\n"u8.ToArray()
        .Concat("theorem Binding.Sub64 : 1 - 0 = 1 - 0 := by\n  rfl\n"u8.ToArray()).ToArray()),
        "A generated source is not the exact substituted text with LF endings and no BOM");
    Expect(Bindings("--check").Code == 0, "Check mode rejected the sources the catalog wrote");
    var before = Sources().ToDictionary(name => name, name => File.ReadAllBytes(Path.Combine(generated, name)));
    Expect(Bindings().Output.Contains("wrote 0 of 6"), "Writing unchanged sources rewrote them");

    var edited = Path.Combine(generated, "Add32scalar.lean");
    File.WriteAllText(edited, "-- edited\n");
    Fails(Bindings("--check"), "Generated source differs", "Check mode accepted an edited source");
    Expect(File.ReadAllText(edited) == "-- edited\n", "Check mode repaired an edited source");
    Bindings();
    Expect(File.ReadAllBytes(edited).AsSpan().SequenceEqual(before["Add32scalar.lean"]),
        "Writing did not restore an edited source");
    var stray = Path.Combine(generated, "Nested", "Stray.lean");
    Directory.CreateDirectory(Path.GetDirectoryName(stray)!);
    File.WriteAllText(stray, "-- stray\n");
    Fails(Bindings("--check"), "No catalog row produces", "Check mode accepted a source no row produces");
    var warned = Bindings();
    Expect(warned.Code == 0 && warned.Output.Contains("WARNING No catalog row produces") && File.Exists(stray),
        "Writing did not warn about a stray source, or deleted it:\n" + warned.Output);
    File.Delete(stray);
    Console.WriteLine("PASS catalog rows, exact LF sources, check mode without writes, edits and strays");

    void Invalid(string expected, string message, Action<JsonObject> edit)
    {
        var document = JsonNode.Parse(Baseline)!.AsObject();
        edit(document["families"]![0]!.AsObject());
        File.WriteAllText(catalog, document.ToJsonString());
        Fails(Bindings("--check"), expected, message);
    }
    JsonObject Variables(string json) => JsonNode.Parse(json)!.AsObject();
    Invalid("expectedContract requires constant and sha256", "A contract without a digest was accepted",
        family => family["gate"]!["expectedContract"] = Variables("""{ "constant": "Add.contract" }"""));
    Invalid("lowercase SHA-256", "A malformed contract digest was accepted", family =>
        family["gate"]!["expectedContract"] = Variables("""{ "constant": "@op@.contract", "sha256": "BAD" }"""));
    Invalid("named execution witness", "An unknown witness kind was accepted", family =>
        family["gate"]!["expectedContract"] = new JsonObject
        {
            ["constant"] = "@op@.contract", ["sha256"] = new string('a', 64),
            ["witness"] = Variables("""{ "theorem": "@op@.run", "kind": "unsupported" }""")
        });
    Invalid("cannot compare independently", "A variant bypassed its gate's contract", family =>
    {
        family["gate"]!["expectedContract"] = new JsonObject
        {
            ["constant"] = "@op@.contract", ["sha256"] = new string('a', 64)
        };
        family["gate"]!["variants"] = JsonNode.Parse("""
            [ { "name": "other", "expect": "certifies", "assembly": "other.dll", "statement": "independent" } ]
            """);
    });
    Invalid("yields gate Add32-scalar twice", "A duplicated gate was accepted", family =>
        family["rows"]!.AsArray().Add(Variables(
            """{ "op": "Add", "symbol": "+", "width": "32", "family": "scalar", "profile": "scalar" }""")));
    Invalid("is given by two dimensions", "A variable of two dimensions was accepted", family =>
        family["dimensions"]![2]![0]!.AsObject().Add("width", "16"));
    Invalid("variable spare of row", "A variable no placeholder uses was accepted", family =>
        family["rows"]![0]!.AsObject().Add("spare", "1"));
    Invalid("cannot fill the template: Template placeholders without a value: tactic",
        "A row without a template value was accepted", family => family["assign"]!.AsArray().RemoveAt(1));
    Invalid("variable tactic of row", "A variable set twice was accepted", family =>
        family["rows"]![0]!.AsObject().Add("tactic", "  omega"));
    Invalid("matches no row of the product", "An exclude that matches nothing was accepted", family =>
        family["exclude"]![0]!["width"] = "16");
    Invalid("rows generate different sources at Add32.lean", "Different sources at one path were accepted",
        family => family["gate"]!["proof"] = "@op@@width@.lean");
    Invalid("Expected a relative Lean source path", "A generated path outside generatedRoot was accepted",
        family => family["gate"]!["proof"] = "../@op@@width@@family@.lean");
    Invalid("outside generatedRoot", "A handwritten proof inside generatedRoot was accepted", family =>
        family["handwritten"]![0]!["proof"] = "proofs/Bindings/Hand.lean");
    Invalid("two handwritten entries match row", "Two handwritten entries for one row were accepted", family =>
        family["handwritten"]!.AsArray().Add(Variables(
            """{ "op": "Add", "width": "64", "proof": "proofs/Other.lean", "theorem": "Hand.other" }""")));
    Invalid("Invalid binding catalog", "An unknown catalog key was accepted", family => family.Add("extra", 1));
    Invalid("Cyclic template placeholder reference", "A cyclic placeholder reference was accepted", family =>
    {
        family["assign"]!.AsArray()[0]!["set"]!["tactic"] = "  @loop@";
        family["assign"]!.AsArray()[0]!["set"]!["loop"] = "@tactic@";
    });

    // Recursive placeholder expansion marks nested variables as used, and an unmatched assign warns instead of failing.
    var nestedDoc = JsonNode.Parse(Baseline)!.AsObject();
    var nestedFamily = nestedDoc["families"]![0]!.AsObject();
    nestedFamily["rows"]![0]!.AsObject()["helper"] = "rfl";
    nestedFamily["assign"]!.AsArray()[0]!["set"]!["tactic"] = "  @step@";
    nestedFamily["assign"]!.AsArray()[0]!["set"]!["step"] = "decide";
    nestedFamily["assign"]!.AsArray().Add(Variables(
        """{ "match": { "family": "unused-profile" }, "set": { "tactic": "  omega" } }"""));
    File.WriteAllText(catalog, nestedDoc.ToJsonString());
    // `helper` is still unused on row 0 because nothing references `@helper@`.
    Fails(Bindings("--check"), "variable helper of row", "An unreferenced nested variable was accepted");
    nestedFamily["rows"]![0]!.AsObject().Remove("helper");
    nestedFamily["assign"]!.AsArray()[0]!["set"]!["step"] = "@leaf@";
    nestedFamily["assign"]!.AsArray()[0]!["set"]!["leaf"] = "decide -- @op@@width@";
    File.WriteAllText(catalog, nestedDoc.ToJsonString());
    var nestedWrite = Bindings();
    Expect(nestedWrite.Code == 0 && nestedWrite.Output.Contains("WARNING ") &&
        nestedWrite.Output.Contains("matches no row") && Bindings("--check").Code == 0,
        "Recursive placeholders or unmatched assign warning failed:\n" + nestedWrite.Output);
    // The rows share the assigned texts, and each expands them with its own values.
    foreach (var name in new[] { "Add32", "Sub64", "Mul8" })
        Expect(File.ReadAllText(Path.Combine(generated, name + "scalar.lean")).Contains($"\n  decide -- {name}\n",
            StringComparison.Ordinal), "Recursive placeholders did not expand to the leaf value of row " + name);

    // Repetition with @for NAME@ ... @end for@, sep "...", empty lists, nested loops, dynamic scoping and errors.
    Directory.Delete(generated, recursive: true);
    var loopTemplate = Path.Combine(root, "templates", "Chain.lean.in");
    File.WriteAllText(loopTemplate,
        "-- @op@ [@for steps sep \", \"@@name@@end for@]\r\n" +
        "theorem Chain.@op@ : True := by\r\n" +
        "@for steps@\r\n" +
        "  @step_line@\r\n" +
        "  @for notes@\r\n" +
        "  -- @note@\r\n" +
        "  @end for@\r\n" +
        "@end for@\r\n" +
        "  trivial\r\n");
    const string LoopBaseline = """
        { "schema": 1, "generatedRoot": "proofs/Bindings", "families": [ {
          "template": "templates/Chain.lean.in",
          "rows": [
            { "op": "TwoHop", "prefix": "h", "steps": [
                { "name": "s1", "rhs": "trivial", "notes": [ { "note": "first" } ] },
                { "name": "s2", "rhs": "h_s1", "notes": [] } ] },
            { "op": "Empty", "prefix": "h", "steps": [] } ],
          "assign": [
            { "match": {}, "set": { "step_line": "have @prefix@_@name@ : True := @rhs@" } } ],
          "gate": { "name": "Chain-@op@", "method": "Ops::@op@", "profiles": [ "scalar" ],
                    "proof": "Chain@op@.lean", "theorem": "Chain.@op@" } } ] }
        """;
    File.WriteAllText(catalog, LoopBaseline);
    var loopWrite = Bindings();
    Expect(loopWrite.Code == 0 && Bindings("--check").Code == 0,
        "Template loop catalog failed:\n" + loopWrite.Output);
    var twoHop = File.ReadAllText(Path.Combine(generated, "ChainTwoHop.lean"));
    Expect(twoHop ==
        "-- TwoHop [s1, s2]\n" +
        "theorem Chain.TwoHop : True := by\n" +
        "  have h_s1 : True := trivial\n" +
        "  -- first\n" +
        "  have h_s2 : True := h_s1\n" +
        "  trivial\n",
        "Expanded multi-hop loop source did not match:\n" + twoHop);
    var emptyHop = File.ReadAllText(Path.Combine(generated, "ChainEmpty.lean"));
    Expect(emptyHop ==
        "-- Empty []\n" +
        "theorem Chain.Empty : True := by\n" +
        "  trivial\n",
        "Expanded empty loop source did not match:\n" + emptyHop);

    void InvalidLoop(string expected, string message, Action<JsonObject> edit, string? customTemplate = null)
    {
        if (customTemplate is not null) File.WriteAllText(loopTemplate, customTemplate);
        var document = JsonNode.Parse(LoopBaseline)!.AsObject();
        edit(document["families"]![0]!.AsObject());
        File.WriteAllText(catalog, document.ToJsonString());
        Fails(Bindings("--check"), expected, message);
    }
    InvalidLoop("variable steps[0].spare of row", "Unused item key inside @for list was accepted", family =>
        family["rows"]![0]!["steps"]![0]!.AsObject()["spare"] = "unused");
    InvalidLoop("expects a string value, not a list", "Using @NAME@ on a list value was accepted", _ => { },
        "-- @steps@\n");
    InvalidLoop("expects a list of objects, not a string", "Using @for NAME@ on a string value was accepted", _ => { },
        "@for op@\n@end for@\n");
    InvalidLoop("Unclosed template loop: @for steps@", "Unclosed @for loop was accepted", _ => { },
        "@for steps@\n@name@\n");
    InvalidLoop("Unexpected @end for@ without a matching @for", "Stray @end for@ was accepted", _ => { },
        "@end for@\n");
    InvalidLoop("Invalid template directive", "Malformed @for directive was accepted", _ => { },
        "@for steps bad@\n@end for@\n");
    InvalidLoop("Cyclic template placeholder reference: @for steps@", "Cyclic @for loop was accepted", family =>
        family["assign"]![0]!["set"]!["step_line"] = "@for steps@@name@@end for@",
        "@for steps@\n@step_line@\n@end for@\n");
    InvalidLoop("Template list entries must be JSON objects", "Non-object list entry was accepted", family =>
        family["rows"]![0]!["steps"] = JsonNode.Parse("""["scalar"]"""));

    Console.WriteLine("PASS catalog rejects duplicate gates, unused or missing variables, " +
        "cycles, conflicts, unsafe paths and @for loop errors");
}
finally
{
    if (Directory.Exists(root)) Directory.Delete(root, recursive: true);
}
