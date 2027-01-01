using System.Globalization;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// A straight-line method returning one element of an array argument, read with `ldelem` or through a helper that
// returns the element's address: stepped on the side where the index is in bounds, where the array's contents
// give the element; an index outside throws, which the precondition must rule out.
internal static partial class ProofOutline
{
    /// <summary>The array read and the index argument of a method returning `values[index]`, and the helper
    /// returning `ref values[index]` it calls instead of `ldelem`, if any.</summary>
    sealed record ArrayAccess(Parameter Array, Parameter Index, ElementHelper? Helper, Arrays.NumericAccess? Load);

    /// <summary>A static method `(T[] values, int index)` whose body only returns `ref values[index]`.</summary>
    sealed record ElementHelper(int Index, MethodDefinition Method, string Name);

    /// <summary>The access of a body that loads an array argument and an `int` argument, reads that element and
    /// returns it, or null for any other body.</summary>
    static ArrayAccess? ArrayRead(Extraction extraction, Specification spec, Method outline)
    {
        // Instructions after the return cannot affect a straight-line read.
        var end = Enumerable.Range(0, outline.InstructionCount)
            .FirstOrDefault(pc => outline.StackCodeAt(pc) == Code.Ret, -1);
        var ops = Enumerable.Range(0, end + 1).Select(pc => (Index: pc, Item: outline.StackCodeAt(pc)))
            .Where(site => site.Item != Code.Nop).ToArray();
        if (LeanEmitter.Narrow(spec.Method.ReturnType) is not null || spec.Method.HasThis ||
            spec.Result is not { Boolean: false, Object: false } || ops.Length < 4 ||
            Argument(ops[0].Index) is not { Shape: ParameterShape.WordArray } array ||
            Argument(ops[1].Index) is not { Shape: ParameterShape.Scalar, Width: 4 } index ||
            spec.Result.Lean != WordType(array.Width) || ops[^1].Item is not Code.Ret)
            return null;
        if (ops.Length == 4 &&
            Arrays.Numeric(ops[2].Item, spec.Method, ops[2].Index) is { Store: false, Signed: false } load &&
            load.Width == array.Width)
            return new(array, index, null, load);
        // A helper's address is loaded with `ldind.i4`, the only indirect load whose step the outline gives.
        if (ops.Length != 5 || array.Width != 4 ||
            ops[3].Item is not Code.Ldind_I4 ||
            extraction.Emitted[0].CallAt(ops[2].Index) is not { Kind: CallKind.Static, Arguments: 2 } call)
            return null;
        return ElementAddress(extraction, call.Method, array.Element!) is { } method
            ? new(array, index, new(call.Method, method, ""), null) : null;

        Parameter? Argument(int pc) => extraction.Emitted[0].ArgumentAt(pc) is int argument &&
            MethodArguments.Plain(spec.Method, argument) ? spec.Parameters[argument] : null;
    }

    /// <summary>Method `index` when it is static `(T[] values, int index)` returning `ref values[index]` of
    /// arrays of `element`, and nothing else.</summary>
    static MethodDefinition? ElementAddress(Extraction extraction, int index, Arrays.Element element)
    {
        var method = extraction.Methods[index];
        var sites = StoreBodySites(extraction, index);
        return !method.HasThis && method.Parameters.Count == 2 && method.ReturnType is ByReferenceType &&
            method.Parameters[0].ParameterType is ArrayType { Rank: 1 } array &&
            WordArrayElement(array.ElementType) == element &&
            method.Parameters[1].ParameterType.FullName is "System.Int32" &&
            extraction.Emitted[index].Frame.HasNoLocals && sites is
                [var arraySite, var indexSite, (null, { OpCode.Code: Code.Ldelema } address, _),
                    (Code.Ret, _, _)] &&
            extraction.Emitted[index].ArgumentAt(arraySite.Pc) == 0 && extraction.Emitted[index].ArgumentAt(indexSite.Pc) == 1 &&
            address.Previous?.OpCode.Code != Code.Readonly && Arrays.ElementStorage(address, extraction.Architecture) == element
            ? method : null;
    }

    /// <summary>The outline of a method returning one element of its array: a split on whether the index is in
    /// bounds, the in-bound side stepped through the element's load and the other a precondition hole.</summary>
    static string ArrayReadLine(Specification spec, ArrayAccess access, Naming naming, Writer lean)
    {
        var (array, index) = (access.Array, access.Index);
        var names = new Names(naming);
        foreach (var binder in spec.Binders) names.Claim(binder.Name, binder.Name);
        var helper = access.Helper is { } called
            ? called with { Name = names.Claim(char.ToLowerInvariant(called.Method.Name[0]) + called.Method.Name[1..],
                "callee" + called.Index.ToString(CultureInfo.InvariantCulture)) }
            : null;
        Header(lean, spec, ["CIL.Verification", "CIL.Safety.SymbolicExecution", "CIL.Safety.ArrayContents"],
            "`postcondition`");
        if (helper is not null) ElementContract(lean, helper, array);
        spec.Placeholders(lean);
        spec.Statement(lean);
        var (bound, item, element, loaded) = (array.Name + "Bound", array.Name + "Item", array.Name + "Found",
            array.Name + "Loaded");
        lean.Line($"  have enteredValid : {array.Name}.validate initial.enterActivation = .ok () := {array.Name}Valid");
        lean.Line($"  by_cases {bound} : {index.Name}.toNat < {array.ElementsName}.length");
        lean.Line($"  · obtain ⟨{item}, {element}, {loaded}⟩ :=");
        lean.Line($"      {array.Name}Contents.enterActivation.array_load enteredValid (by decide) {bound}");
        if (helper is null)
        {
            lean.Line("    refine ⟨CIL.executionBound Extracted.program 0, ?final, ?results, ?run, ?postcondition⟩");
            lean.Line("    case run =>");
            lean.Line($"      cil_checked_steps [{access.Load!.LoadLemma}");
            lean.Line($"        (index := .i32 {index.Name}) rfl {element} {loaded}, {array.Name}Valid]");
        }
        else
        {
            lean.Line($"    have permitted : {helper.Name}Contract.pre ({array.Name}, {index.Name})");
            lean.Line($"        initial.enterActivation := ⟨enteredValid, {array.Name}Type, {array.ElementsName},");
            lean.Line($"      {array.Name}Contents.enterActivation, {bound}⟩");
            lean.Line(
                $"    cil_contract_steps [permitted, {array.Name}Valid, {helper.Name}_holds, {helper.Name}Contract, " +
                "leaveFrame]");
            lean.Line("      with called1 output1 call1");
            lean.Line("    have post1 := call1.post");
            lean.Line($"    dsimp only [{helper.Name}Contract] at post1 ⊢");
            // The helper returns the address of the element the caller's contents name.
            lean.Line("    obtain ⟨rfl, found1⟩ := post1");
            lean.Line($"    cases {element}.symm.trans found1");
            lean.Line($"    have loadedAgain := Eq.trans (loadValue_enterActivation _ _ _ _) {loaded}");
            lean.Line("    cil_contract_steps [loadedAgain]");
        }
        spec.Postcondition(lean, "    ", $"Postcondition of `{array.ElementsName}[{index.Name}.toNat]`");
        lean.Noted("  ", "·", $"`{array.Name}[{index.Name}]` throws outside the array, which the precondition must " +
            "rule out");
        lean.Line("    exfalso");
        lean.Noted("    ", "sorry", $"Precondition excludes an index outside `{array.Name}`");
        Footer(lean);
        return lean.ToString();
    }

    /// <summary>The contract of a helper returning `ref values[index]`, and its proof: it needs element `index`
    /// of the array's contents, writes nothing and returns that element's address.</summary>
    static void ElementContract(Writer lean, ElementHelper helper, Parameter array)
    {
        var (name, width, word) = (helper.Name, array.Width, WordType(array.Width));
        var method = helper.Index.ToString(CultureInfo.InvariantCulture);
        lean.Doc($"`{helper.Method.Name}` as the outline reads its body: it needs element `index` of the " +
            "array's contents, writes nothing and returns that element's address.");
        lean.Line($"def {name}Contract : MethodContract (ArrayView × W32) Reference where");
        lean.Line("  args := fun (values, index) => [.array values, .scalar (.i32 index)]");
        lean.Line("  results result := [.reference (.address result)]");
        lean.Line("  pre := fun (values, index) memory =>");
        lean.Line($"    values.validate memory = .ok () ∧ values.elementType = {array.ArrayElement} ∧");
        lean.Line($"      ∃ elements : List {word}, SpanContents memory values.storage {width} elements ∧");
        lean.Line("        index.toNat < elements.length");
        lean.Line("  footprint := fun _ => []");
        lean.Line("  post := fun (values, index) initial final result =>");
        lean.Line(
            $"    final = initial.enterActivation ∧ arrayElement initial values index.toNat {width} = .ok result");
        lean.Line();
        lean.Doc($"`{helper.Method.Name}` meets its contract; callers use only the contract.");
        lean.Line($"theorem {name}_holds : {name}Contract.Holds Extracted.program {method} := by");
        lean.Line("  rintro ⟨values, index⟩ initial ⟨valid, typed, elements, contents, bound⟩");
        lean.Line("  have enteredValid : values.validate initial.enterActivation = .ok () := valid");
        lean.Line("  obtain ⟨item, found, _⟩ := contents.enterActivation.array_load enteredValid (by decide) bound");
        lean.Wrapped("  refine MethodContract.Holds.intro", ["initial.enterActivation", "item", "?_",
            "(Confined.enterActivation _ _)"], "⟨rfl, found⟩");
        lean.Line("  cil_checked_steps [arrayAddress_of_element true (index := .i32 index) typed rfl found, " +
            "valid,");
        lean.Line("    arrayElement_formed found, leaveFrame]");
        lean.Line();
        lean.Line($"#print axioms {name}_holds");
        lean.Line();
    }
}
