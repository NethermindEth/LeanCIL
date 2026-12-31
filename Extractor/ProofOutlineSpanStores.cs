using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// A method `(Span<T> target, T value)` whose body only stores `value` into `target[0]`: its run is the write
// `WritableSpan.write_head` makes, whether it is the outlined method or a callee of an outlined loop.
internal static partial class ProofOutline
{
    /// <summary>Non-nop outline operations paired with their original CIL instructions.</summary>
    static (Code? Op, Instruction Site, int Pc)[] StoreBodySites(Extraction extraction, int index) =>
        extraction.Methods[index].Body.Instructions
            .Select((site, pc) => (Op: extraction.Emitted[index].StackCodeAt(pc), Site: site, Pc: pc))
            .Where(pair => pair.Op != Code.Nop).ToArray();

    /// <summary>The element width and store of a static method `(Span&lt;T&gt; target, T value)` whose body only
    /// stores `value` into `target[0]`.</summary>
    static (int Width, string Lemma)? SpanStores(Extraction extraction, int index)
    {
        var method = extraction.Methods[index];
        var ops = StoreBodySites(extraction, index);
        if (method.HasThis || method.ReturnType.FullName != "System.Void" || method.Parameters.Count != 2 ||
            WrittenSpanWidth(method.Parameters[0].ParameterType) is not { } width ||
            ElementWidth(method.Parameters[1].ParameterType) != width ||
            !extraction.Emitted[index].Frame.HasNoLocals) return null;
        if (ops is not [(null, var address, _), var head,
                (null, var item, _), var value, var store, (_, { OpCode.Code: Code.Ret }, _)] ||
            extraction.Emitted[index].ConstantAt(head.Pc) != (32, 0L, true) ||
            extraction.Emitted[index].ArgumentAt(value.Pc) != 1 ||
            address.OpCode.Code is not (Code.Ldarga or Code.Ldarga_S) ||
            address.Operand is not ParameterDefinition parameter || MethodArguments.Index(method, parameter) != 0 ||
            Spans.MemberWidth(item, "get_Item", 1, extraction.Architecture) != width || !MethodArguments.Plain(method, 1))
            return null;
        var write = ScalarStore(extraction.Emitted[index], store.Pc, store.Site, extraction.Architecture);
        return width is 4 or 8 && write?.Width == width ? write : null;
    }

    /// <summary>The number of bytes stored and the successful-write theorem for this CIL site.</summary>
    static (int Width, string Lemma)? ScalarStore(Method emitted, int pc, Instruction site, string architecture)
    {
        static (int, string) Transfer(int width) =>
            (width, width == 8 ? "transfer_i64_of_write" : "transfer_i32_of_write");
        return emitted.StackCodeAt(pc) switch
        {
            Code.Stind_I1 => (1, "step_stind_narrow_of_write .i1"),
            Code.Stind_I2 => (2, "step_stind_narrow_of_write .i2"),
            Code.Stind_I4 => (4, "step_stind_narrow_of_write .i4"),
            Code.Stind_I8 => (8, "step_stind_i8_of_write"),
            Code.Stind_I => (8, "step_stind_i_of_write"),
            null when emitted.ObjectAt(pc, Code.Stobj)?.ScalarWidth is int width => Transfer(width),
            null when UnsafeModels.UnalignedStorage(site, "WriteUnaligned", architecture) is { } storage =>
                Transfer(MetadataValidation.PrimitiveWidth(storage)),
            _ => null
        };
    }

    /// <summary>The element width of a writable span of words, or null for any other type.</summary>
    static int? WrittenSpanWidth(TypeReference type) =>
        type is GenericInstanceType { ElementType.FullName: "System.Span`1" } span
            ? ElementWidth(span.GenericArguments[0]) : null;

    /// <summary>The contract proof of a callee that stores its value into the first element of its span.</summary>
    static void SpanStoreContract(Writer lean, int index, string name, string pattern, string value,
        string lemma)
    {
        lean.Line($"  rintro {pattern} memory ⟨rest, span⟩");
        lean.Line($"  dsimp only [{name}Contract] at span");
        lean.Line($"  obtain ⟨item, after, address, found, wrote, confined, filled⟩ :=");
        lean.Line($"    span.enterActivation.write_head {value}");
        lean.Line("  refine MethodContract.Holds.intro after ()");
        lean.Line(
            $"    ⟨CIL.executionBound Extracted.program {name}, ?_⟩ ((Confined.enterActivation _ _).trans confined)");
        lean.Line("    filled");
        // Frame entry below is proved by hand, so the goal names the contract's arguments outright.
        lean.Line($"  dsimp only [{name}Contract]");
        SpanStoreRun(lean, "  ", index, "span", "found", "wrote", "address", lemma);
    }

    /// <summary>The run of method `index` storing into the first element of the nonempty `WritableSpan` named
    /// `span`, given the facts `WritableSpan.write_head` names: entering the frame that homes the span, then
    /// stepping the body.</summary>
    static void SpanStoreRun(Writer lean, string indent, int index, string span, string found, string wrote,
        string address, string lemma)
    {
        lean.Line($"{indent}have valid := {span}.valid");
        lean.Line($"{indent}have width := {span}.elementWidth");
        lean.Line($"{indent}have mode := {span}.mode");
        lean.Line($"{indent}have nonempty := {span}.length_cons.2.1");
        lean.Line($"{indent}apply CIL.Safety.invoke_of_run");
        lean.Line($"{indent}· cil_lookup []");
        lean.Line($"{indent}· cil_checked_side [valid]");
        // Entering the frame homes the span in a local, which the stepping tactics do not set up.
        lean.Line($"{indent}· simp [enterFrame, Extracted.method{index}, makeLocals, " +
            "makeParameterHomes,");
        lean.Line($"{indent}    makeLocal, storeLocal, CIL.Safety.Value.hasUnspecified, width, mode, valid, " +
            "checkedAt,");
        lean.Line($"{indent}    Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]");
        lean.Line($"{indent}  exact ⟨rfl, rfl⟩");
        lean.Line($"{indent}cil_checked_steps [{found}, {lemma} {wrote}, valid, width, mode, nonempty, " +
            $"{address}]");
    }

    /// <summary>The outline of a method that stores its value into the first element of its span: an empty span
    /// throws, which the precondition must rule out, and a nonempty one is stepped through the write.</summary>
    static string SpanStoreLine(Specification spec, string lemma, Writer lean)
    {
        var target = spec.Parameters[0];
        var value = spec.Parameters[1].Name;
        var name = target.Name;
        Header(lean, spec, ["CIL.Verification", "CIL.Safety.SymbolicExecution", "CIL.Safety.SpanWrites"],
            "`postcondition`");
        spec.Placeholders(lean);
        spec.Footprint(lean);
        spec.Statement(lean);
        lean.Line($"  have {name}Checked : WritableSpan initial (footprint {spec.Arguments}) {name} " +
            $"{target.Width} {name}.length :=");
        lean.Line($"    ⟨{name}Valid, {target.Mode}, {name}Width, rfl, {name}Authority⟩");
        lean.Line($"  generalize {name}Count : {name}.length = count at {name}Checked");
        lean.Line("  cases count with");
        lean.Line("  | zero =>");
        lean.Comment("    ", $"`{name}[0]` throws on an empty span, which the precondition must rule out");
        lean.Line("    exfalso");
        lean.Noted("    ", "sorry", $"Precondition excludes an empty `{name}`");
        lean.Line($"  | succ {name}Rest =>");
        lean.Line($"    obtain ⟨{name}Item, {name}After, {name}Address, {name}Found, {name}Wrote, {name}Confined,");
        lean.Line($"      {name}Filled⟩ := {name}Checked.enterActivation.write_head {value}");
        lean.Line($"    have {name}Confined := (Confined.enterActivation _ initial).trans {name}Confined");
        lean.Line($"    refine ⟨CIL.executionBound Extracted.program 0, {name}After, [], ?_, rfl, ?postcondition⟩");
        SpanStoreRun(lean, "    ", 0, name + "Checked", name + "Found", name + "Wrote", name + "Address", lemma);
        lean.Noted("    ", "case postcondition => sorry",
            $"Postcondition, with `{name}Filled` the stored element and `{name}Confined` the rest kept");
        Footer(lean);
        return lean.ToString();
    }
}
