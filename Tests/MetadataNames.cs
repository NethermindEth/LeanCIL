#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Nethermind.LeanCIL;

// Metadata and PDBs allow any text as a name. Copied as they are, these names would end the Lean comment or
// identifier that holds them and leave a command for Lean to run.

// Ends a line comment before the command and hides what follows it.
const string EndsLine = "\n#eval 7\n--";
const string EndsComment = "-/" + EndsLine;
const string EndsIdentifier = "»" + EndsComment;

// A bidirectional override makes a reader see text in another order than Lean does.
const char Override = '\u202E';

// A selector is one line, and allows no whitespace, parentheses or colon in the entry's name.
const string EndsEntry = "-/#eval42/-";
const string EndsEntryType = "»-/ #eval 42 /-«";
const string EncodedEntry = @"-\/#eval42/\-";

var source = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/MetadataNames");
if (Directory.Exists(root)) DeleteTree(root);
using var verification = new Program();
var libraryPath = verification.CheckoutLeanPath();

// Extracts the entry `edit` returns from an edited copy of the examples, writes its outline and elaborates both.
Generated Generate(string name, Func<ModuleDefinition, MethodDefinition> edit, bool elaborate = true)
{
    var directory = Path.Combine(root, name);
    Directory.CreateDirectory(directory);
    var assembly = Path.Combine(directory, "Examples.dll");
    string selector;
    using (var module = ModuleDefinition.ReadModule(source, new ReaderParameters { ReadSymbols = true }))
    {
        var entry = edit(module);
        var parameters = string.Join(',', entry.Parameters.Select(parameter => parameter.ParameterType.FullName));
        selector = $"{entry.DeclaringType.FullName}::{entry.Name}({parameters})";
        module.Write(assembly, new WriterParameters { WriteSymbols = true });
    }
    var extraction = Path.Combine(directory, "Extraction");
    var proof = Path.Combine(directory, "Proof.lean");
    Run(["dotnet", ExtractorPath, "extract", assembly, selector, extraction]);
    var holes = Run(["dotnet", ExtractorPath, "new-proof", extraction, proof])
        .Split('\n').Single(line => line.StartsWith("  Holes: ", StringComparison.Ordinal));
    var extracted = File.ReadAllText(Path.Combine(extraction, "Extracted.lean"));
    var outline = File.ReadAllText(proof);
    if (!elaborate) return new(extracted, outline, holes, null);

    var elaborated = Execute([verification.LeanExecutable, "--root=" + extraction, "-o",
        Path.Combine(directory, "Extracted.olean"), Path.Combine(extraction, "Extracted.lean")],
        leanPath: libraryPath);
    if (elaborated.Code != 0 || ExpectedOutput.Replace(elaborated.Output, "").Trim().Length != 0)
        return new(extracted, outline, holes,
            $"The {name} extraction prints more than its axioms:\n{elaborated.Output}");

    // The outline imports a keyed module that re-exports the extraction.
    var key = KeyedImport.Match(outline).Groups["key"].Value;
    var keyed = Path.Combine(directory, "Extracted", key + ".lean");
    Directory.CreateDirectory(Path.GetDirectoryName(keyed)!);
    File.WriteAllText(keyed, "import Extracted\n");
    var searchPath = directory + Path.PathSeparator + libraryPath;
    Run([verification.LeanExecutable, "--root=" + directory, "-o", Path.ChangeExtension(keyed, ".olean"), keyed],
        leanPath: searchPath);
    var proved = Execute([verification.LeanExecutable, proof], leanPath: searchPath);
    return new(extracted, outline, holes,
        proved.Code != 0 || ExpectedOutput.Replace(proved.Output, "").Trim().Length != 0
            ? $"The {name} outline prints more than its holes and axioms:\n{proved.Output}" : null);
}

// Gives the entry, its parameters and source file, and the listed types, fields and callees hostile names.
static MethodDefinition Rename(ModuleDefinition module, string owner, string method, string[] others)
{
    var declaring = module.GetType("Examples." + owner);
    var entry = declaring.Methods.Single(candidate => candidate.Name == method);
    foreach (var document in entry.DebugInformation.SequencePoints.Select(point => point.Document).Distinct())
        document.Url += EndsLine;
    foreach (var parameter in entry.Parameters) parameter.Name += Override + EndsComment;
    var signature = entry.FullName;
    foreach (var other in others)
    {
        var parts = other.Split("::");
        var type = module.GetType("Examples." + parts[0]);
        // The initial alone keeps generated lines within their limit.
        if (parts.Length == 1)
            type.Name = type.Name[0] + (signature.Contains(type.FullName) ? EndsEntryType : EndsIdentifier);
        else if (type.Fields.SingleOrDefault(field => field.Name == parts[1]) is { } field)
            field.Name = field.Name[0] + EndsIdentifier;
        else
        {
            var callee = type.Methods.Single(candidate => candidate.Name == parts[1]);
            callee.Name = callee.Name[0] + EndsComment;
        }
    }
    entry.Name += EndsEntry;
    return entry;
}

// One method for each kind of outline, with the types, fields and callees its extraction or outline names.
var cases = new (string Owner, string Method, string[] Others)[]
{
    ("Objects", "Detach", ["Node::Next"]),
    ("Objects", "SecondValue", ["Node"]),
    ("Objects", "SetLimit", ["Account::Limit"]),
    ("Objects", "Withdraw", []),
    ("Objects", "Fresh", ["Tally"]),
    ("NodeArrays", "First", ["Bucket", "Bucket::Items"]),
    ("Gauge", "RaisedLevel", ["Gauge::Raise"]),
    ("Gauge", "Current", ["Gauge::Saturate"]),
    ("Gauge", "Total", []),
    ("Loops", "CountCalls", ["Loops::Decrement"]),
    ("Loops", "FillThrough", ["Loops::Put"]),
    ("CheckedArithmetic", "Add", []),
    ("PrimitiveArrays", "ReadInt32", []),
    ("Counter", "WriteRead", []),
    ("OutlineCountdown", "Drain", []),
    ("NarrowTotals", "ReadSum", [])
};
var failures = cases.AsParallel().AsOrdered().Select(item =>
{
    var (owner, method, others) = item;
    var (extracted, outline, _, failure) = Generate(owner + method,
        module => Rename(module, owner, method, others));
    if (failure is not null) return failure;
    // Dropping a hostile name would also elaborate, but would hide from the reader what the metadata holds.
    if (!outline.Contains(method + EncodedEntry, StringComparison.Ordinal))
        return $"The {owner}{method} outline does not name its method:\n{outline}";
    return (extracted + outline).Contains(Override) ? $"{owner}{method} writes a bidirectional override" : null;
}).Where(failure => failure is not null).ToArray();
if (failures.Length == 0)
    Console.WriteLine($"PASS {cases.Length} methods with hostile metadata names extract and outline to inert text");

// Two fields whose names an encoder could write alike must still have a descriptor each: Lean refuses a second
// declaration of one name, and a shared one would state a field's facts of the other.
var similar = new (string Name, string First, string Second)[]
{
    ("Guillemet", "a»", @"a\u00BB"),
    ("LineBreak", "a\n", @"a\u000A"),
    ("Backslash", @"a\\", @"a\"),
    ("Shared", "a»", "a»"),
    // The descriptors name these in their own namespace, where a field of the same name would be read instead.
    ("Reflexivity", "rfl", "_root_"),
    ("Booleans", "true", "false"),
    ("Evidence", "method0", "method0_environment")
};
var collisions = similar.AsParallel().AsOrdered().Select(item =>
{
    var (name, first, second) = item;
    var (extracted, _, _, failure) = Generate("Fields" + name, module =>
    {
        var node = module.GetType("Examples.Node");
        node.Fields.Single(field => field.Name == "Value").Name = first;
        node.Fields.Single(field => field.Name == "Next").Name = second;
        return module.GetType("Examples.Objects").Methods.Single(method => method.Name == "SecondValue");
    });
    if (failure is not null) return failure;
    var descriptors = FieldDescriptor.Matches(extracted)
        .ToDictionary(match => match.Groups["offset"].Value, match => match.Groups["name"].Value);
    return descriptors.Count == 2 && descriptors.Values.Distinct(StringComparer.Ordinal).Count() == 2 ? null
        : $"{name}: fields at offsets " +
            string.Join(", ", descriptors.Select(pair => $"{pair.Key} as {pair.Value}"));
}).Where(failure => failure is not null).ToArray();
if (collisions.Length == 0)
    Console.WriteLine($"PASS {similar.Length} pairs of similar field names keep distinct descriptors");

// Gives each `Type::Field` its new name.
static void RenameFields(ModuleDefinition module, params (string Field, string Name)[] renames)
{
    foreach (var (field, name) in renames)
    {
        var parts = field.Split("::");
        module.GetType("Examples." + parts[0]).Fields.Single(candidate => candidate.Name == parts[1]).Name = name;
    }
}

static MethodDefinition Method(ModuleDefinition module, string owner, string name) =>
    module.GetType("Examples." + owner).Methods.Single(method => method.Name == name);

// Gives the fields and the parameters and locals of the methods, the entry first, names Lean reserves.
static MethodDefinition RenameToKeywords(ModuleDefinition module, string owner, string[] methods, string[] fields)
{
    var keywords = new Queue<string>(["prefix", "until", "_", "notation", "repeat", "axiom", "bind_loop", "sorry",
        "export", "try"]);
    RenameFields(module, [.. fields.Select(field => (field, keywords.Dequeue()))]);
    foreach (var method in methods.Select(name => Method(module, owner, name)))
    {
        foreach (var parameter in method.Parameters) parameter.Name = keywords.Dequeue();
        foreach (var local in method.DebugInformation.GetScopes().SelectMany(scope => scope.Variables))
            local.Name = keywords.Dequeue();
    }
    return Method(module, owner, methods[0]);
}

// Gives a static helper of one word 12 parameters, and its call in the entry the first argument for the others.
static MethodDefinition Widen(ModuleDefinition module, string owner, string name, string helper)
{
    var (entry, callee) = (Method(module, owner, name), Method(module, owner, helper));
    var call = entry.Body.Instructions.Single(instruction => instruction.Operand == callee);
    for (var index = 1; index < 12; index++)
    {
        callee.Parameters.Add(new($"extra{index}", ParameterAttributes.None, callee.Parameters[0].ParameterType));
        entry.Body.GetILProcessor().InsertBefore(call, Instruction.Create(OpCodes.Ldarg_0));
    }
    return entry;
}

// Gives a helper of the entry a name of `length` characters.
static MethodDefinition Lengthen(ModuleDefinition module, string owner, string name, string helper, int length)
{
    Method(module, owner, helper).Name = helper + new string('x', length - helper.Length);
    return Method(module, owner, name);
}

// Gives a parameter of the entry another name.
static MethodDefinition RenameParameter(ModuleDefinition module, string owner, string name, int index, string renamed)
{
    var entry = Method(module, owner, name);
    entry.Parameters[index].Name = renamed;
    return entry;
}

// An entry that reads a field of each of two classes, once `rename` gives them similar names.
static MethodDefinition ReadBoth(ModuleDefinition module, Action<TypeDefinition, TypeDefinition> rename)
{
    var (node, account) = (module.GetType("Examples.Node"), module.GetType("Examples.Account"));
    var entry = Method(module, "Objects", "SecondValue");
    var (body, first) = (entry.Body.GetILProcessor(), entry.Body.Instructions[0]);
    entry.Parameters.Add(new("account", ParameterAttributes.None, account));
    body.InsertBefore(first, Instruction.Create(OpCodes.Ldarg_1));
    var balance = account.Fields.Single(field => field.Name == "Balance");
    body.InsertBefore(first, Instruction.Create(OpCodes.Ldfld, balance));
    body.InsertBefore(first, Instruction.Create(OpCodes.Pop));
    rename(node, account);
    return entry;
}

// An entry that allocates an array of a class with this name inside another class.
static MethodDefinition PairNested(ModuleDefinition module, string name)
{
    var node = module.GetType("Examples.Node");
    module.Types.Remove(node);
    (node.Namespace, node.Name, node.Attributes) = ("", name, TypeAttributes.NestedPublic);
    module.GetType("Examples.NodeArrays").NestedTypes.Add(node);
    return Method(module, "NodeArrays", "Pair");
}

// An entry that takes an array of an enumeration with this name.
static MethodDefinition EnumLength(ModuleDefinition module, string name)
{
    var (entry, element) = (Method(module, "PrimitiveArrays", "Length"), module.GetType("Examples.Unsigned32"));
    element.Name = name;
    entry.Parameters[0].ParameterType = new ArrayType(element);
    return entry;
}

// C# allows these names. An outline that reads one as a keyword, or gives two fields one fact, does not elaborate.
var ordinary = new (string Name, Func<ModuleDefinition, MethodDefinition> Edit)[]
{
    // The return type `void modreq(IsExternalInit)` holds a parenthesis before the one of the parameters.
    ("InitAccessor", module => Method(module, "InitCounter", "set_Value")),
    // The helper's signature, contract and arguments each need more than two lines.
    ("ManyArguments", module => Widen(module, "Gauge", "Twice", "Doubled")),
    ("ManyLoopArguments", module => Widen(module, "Loops", "CountCalls", "Decrement")),
    ("ManyParameters", module =>
    {
        var entry = Method(module, "CheckedArithmetic", "Add");
        for (var index = 0; index < 28; index++)
            entry.Parameters.Add(new($"extra{index}", ParameterAttributes.None, module.TypeSystem.UInt32));
        return entry;
    }),
    // Lines that repeat the helper's name have no comma to break at, and one name can leave its signature no room.
    ("LongCallee", module => Lengthen(module, "Gauge", "Twice", "Doubled", 30)),
    ("LongLoopCallee", module => Lengthen(module, "Loops", "CountCalls", "Decrement", 16)),
    ("LongerCallee", module => Lengthen(module, "Gauge", "Twice", "Doubled", 60)),
    ("LongerLoopCallee", module => Lengthen(module, "Loops", "CountCalls", "Decrement", 60)),
    ("LongObjectCallee", module => Lengthen(module, "Objects", "LinkedValue", "Link", 60)),
    ("LongSpanCallee", module => Lengthen(module, "Loops", "FillThrough", "Put", 60)),
    ("LongWideLoopCallee", module =>
    {
        Widen(module, "Loops", "CountCalls", "Decrement");
        return Lengthen(module, "Loops", "CountCalls", "Decrement", 16);
    }),
    ("NestedPath", module => ReadBoth(module, (node, account) =>
    {
        // `Examples.Owner/Leaf` and `Examples.Owner.Leaf` have one path when both separators become a `.`.
        var owner = new TypeDefinition("Examples", "Owner", TypeAttributes.Public, module.TypeSystem.Object);
        module.Types.Add(owner);
        module.Types.Remove(node);
        (node.Namespace, node.Name, node.Attributes) = ("", "Leaf", TypeAttributes.NestedPublic);
        owner.NestedTypes.Add(node);
        (account.Namespace, account.Name) = ("Examples.Owner", "Leaf");
    })),
    ("SharedFullName", module => ReadBoth(module, (node, account) =>
    {
        // Two classes can have one full name when the name of one holds a `.`.
        (node.Namespace, node.Name) = ("Examples.Owner", "Leaf");
        (account.Namespace, account.Name) = ("Examples", "Owner.Leaf");
    })),
    // The tactic a long name stands in must go on right of where it starts, also after `by`, `try` and `case`.
    ("LongReference", module => RenameParameter(module, "Loops", "FillWords", 0, "destinationBufferData")),
    ("LongSpan", module => RenameParameter(module, "Loops", "FillThrough", 0, "target" + new string('x', 62))),
    ("LongObject", module =>
    {
        RenameFields(module, ("Tagged::Tag", "PrimaryIdentificationTagValueField"));
        return RenameParameter(module, "Objects", "CopyTag", 1, "sourceTaggedRecordContainer");
    }),
    // Only a string has gaps, and a `"` between guillemets starts none.
    ("LongQuotedField", module =>
    {
        RenameFields(module, ("Account::Balance", "a\"" + new string('x', 100)));
        return Method(module, "Objects", "BalanceOf");
    }),
    ("NegativeArgument", module =>
    {
        // The helper takes this constant widened to 64 bits.
        var entry = Method(module, "GenericOwners", "Combined");
        var constant = entry.Body.Instructions.Single(instruction => instruction.OpCode == OpCodes.Ldc_I4_0);
        constant.OpCode = OpCodes.Ldc_I4_M1;
        return entry;
    }),
    // A message of the outline quotes this name.
    ("LongArray", module => RenameParameter(module, "Loops", "SumIndexed", 0, "values" + new string('x', 33))),
    ("LongAssembly", module =>
    {
        // The outline names the class of the elements by its assembly, whose version and key already fill half a line.
        module.Assembly.Name.Name = "Examples." + new string('n', 60);
        return Method(module, "NodeArrays", "Pair");
    }),
    ("DottedElement", module =>
    {
        // Read as one string, the name of the class would be `de` in the namespace `Examples.No`.
        module.GetType("Examples.Node").Name = "No.de";
        return Method(module, "NodeArrays", "Pair");
    }),
    ("LongElement", module =>
    {
        // Lean's default recursion limit covers a class name of about 75 characters.
        module.GetType("Examples.Node").Name = new string('n', 150);
        return Method(module, "Objects", "CopyAndRead");
    }),
    // Lean refuses a field that starts left of the first of its record, and these types are named by records.
    ("NestedElement", module => PairNested(module, "No.de")),
    ("LongNestedElement", module => PairNested(module, "No." + new string('d', 150))),
    ("EnumArray", module => EnumLength(module, "Unsigned32")),
    ("LongEnumArray", module => EnumLength(module, new string('n', 150))),
    ("KeywordField", module => RenameToKeywords(module, "Objects", ["SecondValue"], ["Node::Value", "Node::Next"])),
    ("KeywordObjectCallee", module => RenameToKeywords(module, "Objects", ["LinkedValue", "Link", "SecondValue"],
        ["Node::Value", "Node::Next"])),
    ("KeywordWordCallee", module => RenameToKeywords(module, "Loops", ["CountCalls", "Decrement"], [])),
    ("KeywordSpanCallee", module => RenameToKeywords(module, "Loops", ["FillThrough", "Put"], [])),
    ("OffsetName", module =>
    {
        // The second field, at offset 8, needs guillemets, and the first has the name its facts would get.
        RenameFields(module, ("Account::Limit", "größe"), ("Account::Balance", "Field8_"));
        return Method(module, "Account", "get_Headroom");
    }),
    ("AccessedName", module =>
    {
        // Each field also has a theorem, named for the field with `_accessed` added.
        RenameFields(module, ("Account::Limit", "Balance_accessed"));
        return Method(module, "Account", "get_Headroom");
    }),
    // A class, the length of another parameter's array and a library theorem, which the outline names.
    ("ClassName", module => RenameParameter(module, "Objects", "Replace", 0, "Account")),
    ("LengthName", module => RenameParameter(module, "NodeArrays", "At", 1, "nodesLength")),
    ("TheoremName", module => RenameParameter(module, "Counter", "Add", 0, "add")),
    // The outline is first written with a token like this for each C# name.
    ("TokenName", module => RenameParameter(module, "Objects", "Replace", 1, "given99\u02B9")),
    ("InitialCase", module =>
    {
        // The facts of both fields add the name with a capital first letter to the name of their object.
        RenameFields(module, ("Account::Limit", "balance"));
        return Method(module, "Account", "get_Headroom");
    }),
    ("StoredResult", module =>
    {
        // The field's new value is a sum of fields, which the getter reads in the memory of its own activation.
        var entry = Method(module, "Objects", "Bump");
        var store = entry.Body.Instructions.Single(instruction => instruction.OpCode == OpCodes.Stfld);
        entry.Body.Instructions.Clear();
        foreach (var instruction in new[] { Instruction.Create(OpCodes.Ldarg_0), Instruction.Create(OpCodes.Ldarg_0),
            Instruction.Create(OpCodes.Call, Method(module, "Account", "get_Headroom")), store,
            Instruction.Create(OpCodes.Ret) })
            entry.Body.Instructions.Add(instruction);
        return entry;
    }),
    ("StoredAfterStore", module =>
    {
        // The account that takes the getter's result is pushed after the first store, and the call does not take it.
        var store = Method(module, "Objects", "Bump").Body.Instructions
            .Single(instruction => instruction.OpCode == OpCodes.Stfld);
        var entry = Method(module, "Objects", "DepositBoth");
        entry.Body.Instructions.Clear();
        foreach (var instruction in new[] { Instruction.Create(OpCodes.Ldarg_1), Instruction.Create(OpCodes.Ldarg_2),
            store, Instruction.Create(OpCodes.Ldarg_0), Instruction.Create(OpCodes.Ldarg_1),
            Instruction.Create(OpCodes.Call, Method(module, "Account", "get_Headroom")),
            Instruction.Create(OpCodes.Stfld, (FieldReference)store.Operand), Instruction.Create(OpCodes.Ret) })
            entry.Body.Instructions.Add(instruction);
        return entry;
    }),
    ("PrimedMemory", module =>
    {
        // The outline replaces the memory `initial`, which this name ends in.
        RenameFields(module, ("Account::Balance", "a'initial"));
        return Method(module, "Objects", "BumpBoth");
    }),
    ("OffsetNameStart", module =>
    {
        // The fact of the first field, whose name needs guillemets, adds `Entered` to its name on entry.
        RenameFields(module, ("WordReader::Position", "größe"), ("WordReader::Remaining", "Field0_Entered"));
        return Method(module, "WordReader", "Read");
    }),
    ("OffsetDigits", module =>
    {
        // The eighth store to the field at offset 8 numbers its fact, which must not become the one at offset 88.
        var reader = module.GetType("Examples.WordReader");
        FieldDefinition Padding(int index) => new($"padding{index}", FieldAttributes.Public, module.TypeSystem.UInt64);
        reader.Fields.Insert(0, Padding(0));
        for (var index = 1; index < 10; index++) reader.Fields.Insert(index + 1, Padding(index));
        RenameFields(module, ("WordReader::Position", "größe"), ("WordReader::Remaining", "länge"));
        var increment = Method(module, "WordReader", "Advance").Body.Instructions.SkipLast(1).ToArray();
        var entry = Method(module, "WordReader", "RangeEnd");
        var (body, first) = (entry.Body.GetILProcessor(), entry.Body.Instructions[0]);
        foreach (var instruction in Enumerable.Repeat(increment, 8).SelectMany(copy => copy))
        {
            var copied = Instruction.Create(OpCodes.Nop);
            (copied.OpCode, copied.Operand) = (instruction.OpCode, instruction.Operand);
            body.InsertBefore(first, copied);
        }
        return entry;
    })
};
// A name the outline mistakes for another can also leave a path that is not outlined.
var refused = ordinary.AsParallel().AsOrdered().Select(item =>
{
    var (_, outline, holes, failure) = Generate(item.Name, item.Edit);
    return failure ?? (holes.Contains(", 0 paths not outlined", StringComparison.Ordinal)
        ? null : $"The {item.Name} outline leaves a path:\n{holes}\n{outline}");
}).Where(failure => failure is not null).ToArray();
if (refused.Length == 0)
    Console.WriteLine($"PASS {ordinary.Length} methods whose names are keywords or resemble generated ones");

// A parameter can have any name its outline uses for something else: a class, a hypothesis made from another
// parameter, or a library theorem. No command of an outline may bind a parameter to a name it uses itself.
var shared = new (string Owner, string Method, string Local)[]
{
    ("Objects", "Replace", ""), ("NodeArrays", "At", ""), ("Counter", "Add", ""), ("Loops", "FillWords", ""),
    ("Gauge", "Twice", ""),
    // The cutpoint of a loop binds only the parameters it mentions.
    ("Loops", "Fill", ""),
    // No parameter takes the name of the local, from which the null test makes others.
    ("ItemPool", "IsIdle", "node")
};
var captured = shared.AsParallel().AsOrdered().Select(item =>
{
    var (owner, method, local) = item;
    var plain = Commands(Generate($"{owner}{method}Plain", module => Method(module, owner, method),
        elaborate: false).Outline);
    var names = plain.SelectMany(command => command.Names).Except(plain.SelectMany(command => command.Bound))
        .Except([local]).ToArray();
    var crowded = Commands(Generate($"{owner}{method}Crowded", module =>
    {
        var entry = Method(module, owner, method);
        foreach (var name in names)
            entry.Parameters.Add(new(name, ParameterAttributes.None, module.TypeSystem.UInt32));
        return entry;
    }, elaborate: false).Outline);
    int Bound((string Head, string[] Names, string[] Bound)[] outline) =>
        outline.Single(command => command.Head == "def Precondition").Bound.Length;
    var used = plain.ToLookup(command => command.Head, command => command.Names);
    // An outline can also keep the parameter's name and add a number to its own.
    var taken = crowded.SelectMany(command =>
        command.Bound.Intersect(names).Intersect(used[command.Head].SelectMany(own => own))
            .Where(name => !command.Names.Contains(name + "1"))).Distinct().ToArray();
    return Bound(crowded) != Bound(plain) + names.Length ? $"{owner}.{method} does not bind each added parameter"
        : taken.Length == 0 ? null : $"{owner}.{method} binds parameters to names it uses: {string.Join(' ', taken)}";
}).Where(failure => failure is not null).ToArray();
if (captured.Length == 0)
    Console.WriteLine($"PASS {shared.Length} outlines bind no parameter to a name they use for something else");

// The commands of an outline, each with its first two words, the names it holds and those it binds.
static (string Head, string[] Names, string[] Bound)[] Commands(string outline) =>
    [.. CommandStart.Split(LeanComment.Replace(outline, "")).Select(command => (
        string.Join(' ', command.Split((char[]?)null, 3).Take(2)),
        UnqualifiedName.Matches(command).Select(match => match.Value).Distinct().ToArray(),
        BinderNames.Matches(command).SelectMany(match => match.Groups["name"].Captures)
            .Select(capture => capture.Value).Distinct().ToArray()))];

// An outline breaks the full name of a struct element over lines. A name of 46 characters fills the line it starts
// on, and a break must split no escape.
string[] elements = [.. new[] { 46, 47, 48, 300 }.Select(length => new string('n', length)),
    new string('"', 100), "n" + new string('"', 100)];
var wrapped = elements.AsParallel().AsOrdered().Select((element, index) =>
{
    var (_, outline, _, failure) = Generate($"Element{index}", module =>
    {
        module.GetType("Examples.AggregateArrays/Pair").Name = element;
        return Method(module, "AggregateArrays", "ConstructedLength");
    });
    // An outline that names another type can still elaborate. A string gap reads as no text.
    var name = $"::Examples.AggregateArrays/{element}";
    return failure ?? (StringGap.Replace(outline, "").Contains(IdentityText.Quote(name)[1..], StringComparison.Ordinal)
        ? null : $"The outline does not name the element {name}:\n{outline}");
}).Where(failure => failure is not null).ToArray();
if (wrapped.Length == 0)
    Console.WriteLine($"PASS {elements.Length} long names of struct elements are written over lines");

// The generator rewrites these words and breaks lines at these spaces and commas, except inside a name. The outline
// must say what it says of the field's own name.
const string Words = " initial, stored1--(b,c)";
var worded = new (string Owner, string Method, string Field, int Offset, string Words, string? Memory)[]
{
    ("SampleArrays", "ReadAfterEcho", "Account::Limit", 8, Words, "initial"),
    ("Objects", "BumpBoth", "Account::Balance", 0, Words, "initial"),
    ("WordReader", "ReadSaved", "WordReader::Position", 0, " stored1", "stored1"),
    ("Gauge", "Recorded", "Gauge::Level", 0, Words + " and several more words", null),
    ("Gauge", "Recorded", "Gauge::Level", 0, " sorry -- not outlined: b", null)
};
var changed = worded.AsParallel().AsOrdered().Select((item, index) =>
{
    var (owner, method, field, offset, words, memory) = item;
    var name = field[(field.IndexOf("::", StringComparison.Ordinal) + 2)..];
    var plain = Generate($"Plain{index}", module => Method(module, owner, method));
    var spelled = Generate($"Words{index}", module =>
    {
        RenameFields(module, (field, name + words));
        return Method(module, owner, method);
    });
    if ((plain.Failure ?? spelled.Failure) is { } failure) return failure;
    // A field can also have exactly the name of a memory in the outline.
    if (memory is not null && Generate($"Memory{index}", module =>
        {
            RenameFields(module, (field, memory));
            return Method(module, owner, method);
        }) is var shared && (shared.Failure is not null || shared.Holes != plain.Holes))
        return shared.Failure ?? $"{owner}.{method} reads the field `{memory}` as a memory:\n{shared.Outline}";
    // The field's facts are named by its offset, because its own name cannot be part of an identifier.
    var restored = spelled.Outline.Replace($"«{name}{words}»", name).Replace($"Field{offset}_", name);
    return Code(restored) == Code(plain.Outline) && spelled.Holes == plain.Holes ? null
        : $"{owner}.{method} says something else of `{name}{words}`:\n{spelled.Holes}\n{spelled.Outline}";
}).Where(failure => failure is not null).ToArray();
if (changed.Length == 0)
    Console.WriteLine($"PASS {worded.Length} field names holding words and breaks of the generator's own");

// A helper and a source file can have the names of holes, also where a comment wraps before the file's name.
var plainly = Generate("PlainHoles", module => Method(module, "Loops", "CountCalls"));
var miscounted = plainly.Failure ?? new[] { "sorry", "not outlined: sorry" }.Select((helper, index) =>
{
    var named = Generate($"NamedHoles{index}", module =>
    {
        var entry = Method(module, "Loops", "CountCalls");
        Method(module, "Loops", "Decrement").Name = helper;
        foreach (var document in entry.DebugInformation.SequencePoints.Select(point => point.Document).Distinct())
            document.Url = new string('x', 94) + " not outlined: sorry.cs";
        return entry;
    });
    return named.Failure ?? (!named.Outline.Contains("\n-- not outlined: sorry.cs", StringComparison.Ordinal)
        ? "No comment line starts like a path that is not outlined:\n" + named.Outline
        : named.Holes != plainly.Holes ? $"The name `{helper}` counts as a hole:\n{plainly.Holes}\n{named.Holes}"
        : null);
}).FirstOrDefault(failure => failure is not null);
if (miscounted is null) Console.WriteLine("PASS names that spell a hole are not counted as one");

// A source without its comments and spacing, which a longer name moves.
static string Code(string source) => Spacing.Replace(LeanComment.Replace(source, ""), "");

// A parameter's name can start a wrapped comment line with an import. Unread, it still has to be there.
var imported = Generate("Import", module =>
{
    var entry = Method(module, "CheckedArithmetic", "Add");
    entry.Parameters[0].Name = new string('x', 95) + " import Examples.Support -- ";
    return entry;
});
var unread = imported.Failure ?? (!imported.Outline.Contains("\n    import Examples.Support -- ",
        StringComparison.Ordinal) ? "No comment line starts with the import:\n" + imported.Outline
    : SourceImports(imported.Outline).Contains("Examples.Support") ? "The import in a comment is read as one" : null);
if (unread is null) Console.WriteLine("PASS an import spelled by a parameter's name is not read as one");

// Lean reads a token as a keyword wherever it stands, so a new one shaped like an identifier needs guillemets too.
var sources = Directory.EnumerateFiles(root, "*.lean", SearchOption.AllDirectories).Select(File.ReadAllText).ToArray();
var library = sources.SelectMany(text => LibraryImport.Matches(text)).Select(match => match.Groups["module"].Value)
    .Prepend("CIL").Distinct();
var opened = sources.SelectMany(text => LibraryScope.Matches(text)).Select(match => match.Value.TrimEnd()).Distinct();
var listing = Path.Combine(root, "Tokens.lean");
File.WriteAllText(listing, string.Join("\n", library.Select(module => "import " + module).Concat(opened)) + """

    run_cmd for token in (Lean.Parser.getTokenTable (← Lean.getEnv)).values do IO.println token

    """);
var tokens = Run([verification.LeanExecutable, listing], leanPath: libraryPath)
    .Split('\n', StringSplitOptions.TrimEntries).Where(IdentityText.IsPlain).ToArray();
var unquoted = tokens.Except(IdentityText.Keywords, StringComparer.Ordinal).Order(StringComparer.Ordinal).ToArray();
var unlisted = !tokens.Contains("theorem") ? "Lean lists no token `theorem`"
    : unquoted.Length != 0 ? "Add these tokens to IdentityText.Keywords: " + string.Join(' ', unquoted) : null;
if (unlisted is null)
    Console.WriteLine($"PASS {tokens.Length} tokens shaped like identifiers are written in guillemets");

string?[] problems = [.. failures, .. collisions, .. refused, .. captured, .. wrapped, .. changed, miscounted,
    unread, unlisted];
if (problems.Any(problem => problem is not null))
    throw new InvalidOperationException(string.Join("\n", problems.Where(problem => problem is not null)));

// The sources generated for an entry, the holes `new-proof` counts in the outline, and what is wrong with them.
sealed record Generated(string Extraction, string Outline, string Holes, string? Failure);

partial class Program
{
    [GeneratedRegex(@"\Aimport Extracted\.(?<key>\w+)\n")]
    private static partial Regex KeyedImport { get; }

    // A command that left its comment prints something else, or is a syntax error.
    [GeneratedRegex(@"^(?:.*: warning: declaration uses `sorry`|'[^']+' (?:does not depend on any axioms|" +
        @"depends on axioms: \[[^\]]*\]))\r?$", RegexOptions.Multiline)]
    private static partial Regex ExpectedOutput { get; }

    // `(name := term)` names an argument of the applied constant, which no binder captures.
    [GeneratedRegex(@"(?<![\w.])(?!(?<=\()\w+ :=)[A-Za-z_]\w*")]
    private static partial Regex UnqualifiedName { get; }

    [GeneratedRegex(@"\((?:(?<name>\w+)\s+)+:\s")]
    private static partial Regex BinderNames { get; }

    [GeneratedRegex(@"\n(?=\S)")]
    private static partial Regex CommandStart { get; }

    [GeneratedRegex(@"\s+")]
    private static partial Regex Spacing { get; }

    [GeneratedRegex(@"\\\n\s*")]
    private static partial Regex StringGap { get; }

    // Generated comments hold no nested ones, because the generator encodes both delimiters.
    [GeneratedRegex(@"--[^\n]*|/-[\s\S]*?-/")]
    private static partial Regex LeanComment { get; }

    [GeneratedRegex(@"^import (?<module>CIL\.\S+)\r?$", RegexOptions.Multiline)]
    private static partial Regex LibraryImport { get; }

    [GeneratedRegex("^ *open CIL.*$", RegexOptions.Multiline)]
    private static partial Regex LibraryScope { get; }

    [GeneratedRegex(@"^@\[reducible\] def (?<name>.+) : Safety\..+ := ⟨type, (?<offset>\d+)⟩\r?$",
        RegexOptions.Multiline)]
    private static partial Regex FieldDescriptor { get; }
}
