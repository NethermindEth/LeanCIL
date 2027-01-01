using System.Text;
using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// Named fields of the admitted classes an extraction's methods access, so proofs say `Account.Balance`
// instead of an owner and offset. Each name is checked in Lean against an emitted field access.
internal static partial class ClassViews
{
    /// <summary>What a class instance field holds: a word, an object reference, the origin of a whole array of
    /// a value element, or the start of its own struct allocation.</summary>
    internal enum FieldKind { Word, Reference, Array, Aggregate }

    /// <summary>A class instance field access: a load or store at model offset `Offset` of an instance of
    /// `Owner`, of a word of `Width` bytes, an object reference, or an array of `Element`.</summary>
    internal sealed record FieldOperation(bool Store, string Owner, int Offset, FieldKind Kind, int? Width,
        bool Signed, Arrays.Element? Element);

    /// <summary>One field access: the method and pc whose emitted operation loads or stores the field.</summary>
    internal sealed record Access(FieldDefinition Field, TypeReference Owner, int Method, int Pc,
        FieldOperation Operation, string Operand)
    {
        internal string MethodName => $"method{Method}";
        internal string InstructionFact => $"{MethodName}_instruction{Pc}";
        internal string Environment => $"{MethodName}_environment";
        internal string ShapeFact => $"{Operand}_shape";
    }

    /// <summary>A named field of a class: where it lives, what it holds, and which methods load and store it.
    /// </summary>
    internal sealed record Field(string Name, int Offset, FieldKind Kind, int? Width, Arrays.Element? Element,
        int[] Loaders,
        int[] Storers)
    {
        /// <summary>The name as a Lean identifier.</summary>
        internal string Lean => IdentityText.Identifier(Name);
    }

    /// <summary>A class's `Extracted.Classes` namespace: its full name, Lean path and named fields.</summary>
    internal sealed record View(string FullName, string Path, string Type, Field[] Fields);

    /// <summary>The named class field accessed by a reachable load or store.</summary>
    internal static Access? Of(Instruction instruction, int method, int pc, string operand,
        MetadataValidation.LayoutContext layouts)
    {
        if (instruction is not { OpCode.Code: Code.Ldfld or Code.Stfld, Operand: FieldReference field } ||
            !ObjectTypes.Candidate(field.DeclaringType)) return null;
        var resolved = field.Resolve() ?? throw new InvalidDataException("Unresolved field");
        var operation = ObjectTypes.FieldOperation(field, resolved, instruction.OpCode.Code == Code.Stfld,
            address: false, layouts);
        // Struct-typed fields have no named descriptor yet.
        if (operation.Kind == FieldKind.Aggregate) return null;
        return new(resolved, field.DeclaringType, method, pc, operation, operand);
    }

    /// <summary>The views of the classes whose fields the accesses touch, each field named once per class.
    /// </summary>
    internal static View[] Views(IEnumerable<Access> accesses, MetadataValidation.LayoutContext layouts)
    {
        // Two classes can have one full name, in two assemblies or when a name holds a `.`, but not one type.
        var classes = accesses.GroupBy(access => access.Operation.Owner, StringComparer.Ordinal)
            .OrderBy(group => group.First().Owner.FullName, StringComparer.Ordinal)
            .ThenBy(group => group.Key, StringComparer.Ordinal).ToArray();
        var shortNames = classes.GroupBy(group => ShortName(group.First().Owner), StringComparer.Ordinal)
            .ToDictionary(group => group.Key, group => group.Count(), StringComparer.Ordinal);
        string PathOf(TypeReference type, string suffix = "")
        {
            string[] names = shortNames[ShortName(type)] == 1 ? [ShortName(type)] : type.FullName.Split('.', '/');
            names[^1] += suffix;
            return string.Join('.', names.Select(IdentityText.Identifier));
        }
        var paths = classes.Select(owner => PathOf(owner.First().Owner)).ToHashSet(StringComparer.Ordinal);
        var given = new HashSet<string>(StringComparer.Ordinal);
        return [.. classes.Select(owner =>
        {
            var type = owner.First().Owner;
            var path = PathOf(type);
            // `A.B.C` and `A.B/C` have one path. The first keeps it, and the other gets a number no class has.
            if (!given.Add(path))
                for (var suffix = 1; !paths.Add(path); suffix++) path = PathOf(type, suffix.ToString());
            // In the namespace of the class, Lean would read a field of one of these names where `Emit` writes it.
            string[] written = ["type", "_root_", "rfl", "true", "false", .. owner.SelectMany(access =>
                new[] { access.MethodName, access.InstructionFact, access.Environment, access.ShapeFact })];
            var used = written.Select(IdentityText.Identifier).ToHashSet(StringComparer.Ordinal);
            var fields = owner.GroupBy(access => access.Field)
                .OrderBy(group => layouts.ClassFieldIndex(type, group.Key))
                .Select(group =>
                {
                    var wanted = FieldName(group.Key);
                    var name = wanted;
                    // A field's descriptor and its `_accessed` theorem share the namespace with those of the others.
                    string[] Declared() => [IdentityText.Identifier(name), IdentityText.Identifier(name + "_accessed")];
                    for (var suffix = 1; used.Overlaps(Declared()); suffix++) name = wanted + suffix;
                    used.UnionWith(Declared());
                    var operation = group.First().Operation;
                    int[] Methods(bool store) => [.. group.Where(access => access.Operation.Store == store)
                        .Select(access => access.Method).Distinct().Order()];
                    return new Field(name, operation.Offset, operation.Kind, operation.Width, operation.Element,
                        Methods(false), Methods(true));
                }).ToArray();
            return new View(type.FullName, path, owner.Key, fields);
        })];
    }

    /// <summary>
    /// The `Extracted.Classes` namespace: per class, its type and one descriptor per accessed field with a theorem
    /// that the descriptor is the operand of the access it names. Empty when no method accesses a class field.
    /// </summary>
    internal static string Emit(IEnumerable<Access> accesses, View[] views, bool instructionFacts)
    {
        if (views.Length == 0) return "";
        var first = accesses.GroupBy(access => (access.Operation.Owner, access.Operation.Offset))
            .ToDictionary(group => group.Key,
                group => group.OrderBy(access => access.Method).ThenBy(access => access.Pc).First());
        var lean = new StringBuilder();
        lean.AppendLine("namespace Classes");
        foreach (var view in views)
        {
            lean.AppendLine("-- " + IdentityText.Comment(
                $"The fields of `{view.FullName}` this extraction's methods load or store."));
            lean.AppendLine($"namespace {view.Path}");
            lean.AppendLine($"@[reducible] def type : Extraction.TypeExpr := {view.Type}");
            foreach (var field in view.Fields)
            {
                var access = first[(view.Type, field.Offset)];
                var descriptor = field.Kind switch
                {
                    FieldKind.Word => $"Safety.WordField {field.Width}",
                    FieldKind.Array => $"Safety.ArrayField {field.Element!.Expression}",
                    _ => "Safety.ReferenceField"
                };
                var described = $"`{access.Field.FieldType.FullName} {view.FullName}::{access.Field.Name}`, " +
                    $"at model offset {field.Offset}.";
                lean.AppendLine($"/-- {IdentityText.Comment(described)} -/");
                lean.AppendLine($"@[reducible] def {field.Lean} : {descriptor} := ⟨type, {field.Offset}⟩");
                var store = access.Operation.Store ? "true" : "false";
                var proof = instructionFacts ?
                    $"{field.Lean}.accessedBy_of_shape {store} {access.InstructionFact} rfl " +
                    $"({access.ShapeFact} {access.Environment})" : LeanEmitter.Decide;
                lean.AppendLine($"theorem {IdentityText.Identifier(field.Name + "_accessed")} : " +
                    $"({access.MethodName}.code[{access.Pc}]?).any " +
                    $"({field.Lean}.accessedBy {access.MethodName}) = true := {proof}");
            }
            lean.AppendLine($"end {view.Path}");
        }
        lean.AppendLine("end Classes");
        return lean.ToString();
    }

    static string ShortName(TypeReference type) => type.Name;

    /// <summary>The name C# source gives a field: an auto-property's backing field takes its property's.</summary>
    internal static string FieldName(FieldDefinition field) =>
        BackingField.Match(field.Name) is { Success: true } backing ? backing.Groups[1].Value : field.Name;

    [GeneratedRegex(@"\A<([A-Za-z_][A-Za-z0-9_]*)>k__BackingField\z")]
    private static partial Regex BackingField { get; }
}
