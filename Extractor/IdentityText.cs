using System.Buffers.Binary;
using System.Collections.Immutable;
using System.Globalization;
using System.Numerics;
using System.Text;
using System.Text.Encodings.Web;
using System.Text.Json;
using System.Text.RegularExpressions;

namespace Nethermind.LeanCIL;

/// <summary>The codes, escapes and fallbacks CIL/Identity.lean gives names and literals, and the spellings that keep
/// a name inside the Lean literal, comment or identifier that holds it.</summary>
internal static partial class IdentityText
{
    static readonly UTF8Encoding StrictUtf8 = new(false, true);

    /// <summary>The UTF-8 bytes of a name; a lone surrogate, which no <c>#Strings</c> entry decodes to, fails.
    /// </summary>
    internal static byte[] Utf8(string text)
    {
        try
        {
            return StrictUtf8.GetBytes(text);
        }
        catch (EncoderFallbackException error)
        {
            throw new InvalidDataException($"Metadata name without UTF-8 bytes: {error.Message}", error);
        }
    }

    /// <summary>The text of UTF-8 bytes, or null when they are not UTF-8, as <c>String.fromUTF8?</c> decides.
    /// </summary>
    internal static string? DecodeUtf8(byte[] bytes)
    {
        try
        {
            return StrictUtf8.GetString(bytes);
        }
        catch (DecoderFallbackException)
        {
            return null;
        }
    }

    /// <summary>Whether every surrogate in <paramref name="units"/> is a high one followed by a low one.</summary>
    internal static bool WellFormed(ReadOnlySpan<char> units)
    {
        for (int index = 0; index < units.Length; index++)
        {
            if (!char.IsSurrogate(units[index])) continue;
            if (!char.IsHighSurrogate(units[index]) || index + 1 == units.Length ||
                !char.IsLowSurrogate(units[index + 1])) return false;
            index++;
        }
        return true;
    }

    /// <summary>The bytes after a leading 1 as one big-endian number.</summary>
    internal static BigInteger Code(ReadOnlySpan<byte> bytes)
    {
        byte[] digits = new byte[bytes.Length + 1];
        digits[0] = 1;
        bytes.CopyTo(digits.AsSpan(1));
        return new(digits, isUnsigned: true, isBigEndian: true);
    }

    /// <summary>The UTF-16 code units after a leading 1 as one big-endian number in base 65536.</summary>
    internal static BigInteger Code(ReadOnlySpan<char> units)
    {
        byte[] digits = new byte[2 * units.Length + 2];
        digits[1] = 1;
        for (int index = 0; index < units.Length; index++)
            BinaryPrimitives.WriteUInt16BigEndian(digits.AsSpan(2 * index + 2), units[index]);
        return new(digits, isUnsigned: true, isBigEndian: true);
    }

    /// <summary>The raw structure of a code, <c>rawCodeDisplay</c>.</summary>
    internal static string RawCode(BigInteger code) =>
        $$"""{ code := 0x{{Hex(code)}} }""";

    /// <summary>The minimal lowercase unsigned hexadecimal digits of a natural code.</summary>
    internal static string Hex(BigInteger code)
    {
        string digits = Convert.ToHexStringLower(code.ToByteArray(isUnsigned: true, isBigEndian: true));
        return digits[0] == '0' && digits.Length > 1 ? digits[1..] : digits;
    }

    /// <summary>The number of characters Lean counts in <paramref name="text"/>: its Unicode scalar values.
    /// </summary>
    internal static int Columns(string text)
    {
        int count = 0;
        foreach (Rune _ in text.EnumerateRunes()) count++;
        return count;
    }

    /// <summary>Inclusive code point ranges of <c>CIL.invisibleRanges</c>: Unicode categories Cc, Cf, Zl and Zp
    /// and the non-ASCII characters of Zs.</summary>
    internal static readonly ImmutableArray<(int Low, int High)> InvisibleRanges =
    [
        (0x0000, 0x001F), (0x007F, 0x00A0), (0x00AD, 0x00AD), (0x0600, 0x0605), (0x061C, 0x061C),
        (0x06DD, 0x06DD), (0x070F, 0x070F), (0x0890, 0x0891), (0x08E2, 0x08E2), (0x1680, 0x1680),
        (0x180E, 0x180E), (0x2000, 0x200F), (0x2028, 0x202F), (0x205F, 0x2064), (0x2066, 0x206F),
        (0x3000, 0x3000), (0xFEFF, 0xFEFF), (0xFFF9, 0xFFFB), (0x110BD, 0x110BD), (0x110CD, 0x110CD),
        (0x13430, 0x1343F), (0x1BCA0, 0x1BCA3), (0x1D173, 0x1D17A), (0xE0001, 0xE0001), (0xE0020, 0xE007F)
    ];

    static bool Invisible(Rune rune)
    {
        foreach (var (low, high) in InvisibleRanges)
            if (low <= rune.Value && rune.Value <= high) return true;
        return false;
    }

    const int UnicodeEscapeLimit = 0x10000;

    // escapedText?: null when an invisible character lies above U+FFFF, which a Lean string cannot escape.
    static string? Escaped(string text, bool quoted, bool sourceLiteral = false)
    {
        StringBuilder escaped = new(text.Length);
        foreach (Rune rune in text.EnumerateRunes())
        {
            // Lean accepts four hex digits per escape. A supplementary scalar is one source character.
            bool escape = sourceLiteral ? rune.IsBmp && JavaScriptEncoder.Default.WillEncode(rune.Value)
                : Invisible(rune);
            if (escape && rune.Value >= UnicodeEscapeLimit) return null;
            if (rune.Value == '\\') escaped.Append(@"\\");
            else if (quoted && rune.Value == '"') escaped.Append("\\\"");
            else if (escape) AppendCode(escaped, rune);
            else if (rune.IsBmp) escaped.Append((char)rune.Value);
            else escaped.Append(rune.ToString());
        }
        return escaped.ToString();
    }

    // Four digits after `\u` or eight after `\U`, so the text that follows cannot extend the code.
    static void AppendCode(StringBuilder text, Rune rune) => _ = rune.IsBmp
        ? text.Append(CultureInfo.InvariantCulture, $"\\u{rune.Value:X4}")
        : text.Append(CultureInfo.InvariantCulture, $"\\U{rune.Value:X8}");

    static void AppendVisible(StringBuilder text, Rune rune)
    {
        if (Invisible(rune)) AppendCode(text, rune);
        else text.Append(rune.ToString());
    }

    /// <summary>The text <c>readableText?</c> writes: escaped, with a leading <c>{</c> written <c>\{</c>.
    /// </summary>
    internal static string? Readable(string text) =>
        Escaped(text, false) is { } escaped ? (text.StartsWith('{') ? $"""\{escaped}""" : escaped) : null;

    /// <summary>The Lean string literal <c>quotedText?</c> writes for <paramref name="text"/>.</summary>
    internal static string? Quoted(string text) => Escaped(text, true) is { } escaped ? $"\"{escaped}\"" : null;

    /// <summary>A Lean source literal preserving every Unicode scalar of its input.</summary>
    internal static string Quote(string text) => WellFormed(text)
        ? $"\"{Escaped(text, quoted: true, sourceLiteral: true)}\""
        : throw new InvalidDataException("A Lean string cannot represent an unpaired surrogate.");

    /// <summary>The text of a Lean comment: one line that neither closes a block comment nor opens a nested one.
    /// </summary>
    /// <remarks>Encode the whole text between the comment's delimiters. A delimiter can also form where a name meets
    /// the words around it.</remarks>
    internal static string Comment(string text)
    {
        StringBuilder comment = new(text.Length);
        int previous = 0;
        foreach (Rune rune in text.EnumerateRunes())
        {
            if ((previous, rune.Value) is ('-', '/') or ('/', '-')) comment.Append('\\');
            AppendVisible(comment, rune);
            previous = rune.Value;
        }
        return comment.ToString();
    }

    /// <summary>Whether a longer Lean identifier can hold the name as it is, even one that is a keyword.</summary>
    internal static bool IsPlain(string name) => PlainIdentifier.IsMatch(name);

    /// <summary>One component of a Lean name: a plain identifier that is no keyword as it is, and any other name
    /// between guillemets, which nothing in it closes. Distinct names have distinct spellings.</summary>
    internal static string Identifier(string name)
    {
        if (IsPlain(name) && !Keywords.Contains(name)) return name;
        StringBuilder quoted = new("«", name.Length + 2);
        foreach (Rune rune in name.EnumerateRunes())
        {
            // An escaped backslash keeps a name that spells out an escape apart from the name it escapes.
            if (rune.Value == '\\') quoted.Append(@"\\");
            else if (rune.Value is '«' or '»') AppendCode(quoted, rune);
            else AppendVisible(quoted, rune);
        }
        return quoted.Append('»').ToString();
    }

    /// <summary>The words an identifier cannot be: every identifier-shaped token of Lean and of the CIL library, and
    /// `case`, `obtain` and `this`, which a tactic or a term can read as its own.</summary>
    internal static readonly HashSet<string> Keywords = new("""
        _ abbrev add_decl_doc allocating assert_not_exists assert_not_imported at attribute axiom bif bind_call
        bind_callee bind_cutpoint bind_entry bind_import bind_loop bind_method binder_predicate break
        builtin_cbv_simproc builtin_cbv_simproc_decl builtin_dsimproc builtin_dsimproc_decl builtin_grind_propagator
        builtin_initialize builtin_simproc builtin_simproc_decl by by_elab calc case catch cbv_eval cbv_simproc
        cbv_simproc_decl cil_decoded_method cil_evaluated cil_field_shape cil_instruction_equations cil_pin_index
        cil_resolution_facts cil_runtime_models cil_value_shape cil_value_steps class coinductive coinductive_fixpoint
        continue dbg_trace declare_bitwise_int_theorems declare_bitwise_uint_theorems declare_command_config_elab
        declare_command_config_elab_legacy declare_config_elab declare_config_elab_legacy declare_core_config_elab
        declare_decidable_int_quantifiers declare_decidable_uint_quantifiers declare_eval_bin declare_eval_bin_bitwise
        declare_eval_bin_bool_pred declare_int_theorems declare_simp_like_tactic declare_sint_simprocs
        declare_syntax_cat declare_term_config_elab declare_uint_simprocs declare_uint_theorems decreasing_by def
        def_eval_config_item deprecated_module deprecated_syntax deriving do docs_to_verso dsimproc dsimproc_decl elab
        elab_rules elab_stx_quot else end eval_prec eval_prio example exists export extends finally for forall from
        from_rows fun generalizing grind_annotated grind_pattern grind_propagator have haveI hiding idbg if
        if_extracted import in include include_str inductive inductive_fixpoint inferInstanceAs infix infixl infixr
        init_grind_norm init_quot initialize instance leading_parser let let_delayed let_expr let_fun let_tmp letI
        local local_named logNamedError logNamedErrorAt logNamedWarning logNamedWarningAt macro macro_rules match
        match_expr matches matching max_prec meta method_named mod_cast monotonicity_by mut mutual namespace nat_lit
        no_index nofun nomatch noncomputable nonrec norm_cast_add_elim notation obtain omit opaque open partial
        partial_fixpoint postfix prefix private Prop protected public recall recommended_spelling
        register_builtin_option register_error_explanation register_grind_attr register_label_attr register_linter_set
        register_option register_parser_alias register_simp_attr register_sym_dsimp register_sym_simp
        register_sym_simp_attr register_tactic_tag renaming repeat reprove return run_cmd run_elab run_meta scoped
        seal section set_library_suggestions set_option show show_panel_widgets show_term show_term_elab simplifying
        simproc simproc_decl sorry Sort StateRefT structure suffices syntax tactic_alt tactic_extension tactic_name
        tactic_tag termination_by test_extern then theorem this throwError throwErrorAt throwNamedError
        throwNamedErrorAt trailing_parser try Type unif_hint universe unless unlock_limits unsafe unseal until using
        variable where while with with_annotate_term with_weak_namespace without_expected_type
        """.Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries), StringComparer.Ordinal);

    [GeneratedRegex(@"\A[A-Za-z_][A-Za-z0-9_']*\z")]
    private static partial Regex PlainIdentifier { get; }

    /// <summary>A Lean list whose strings preserve the scalar values in enumeration order.</summary>
    internal static string QuoteList(IEnumerable<string> values) => $"""[{string.Join(",", values.Select(Quote))}]""";

    /// <summary>Source literals from Quote use the common Lean and JSON escapes.</summary>
    internal static string ReadLiteral(string literal) =>
        JsonSerializer.Deserialize<string>(literal) ?? throw new JsonException("Expected a quoted source path.");
}
