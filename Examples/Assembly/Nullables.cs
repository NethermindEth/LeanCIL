using System.Runtime.CompilerServices;

namespace Examples;

/// <summary>A struct holding a nullable field, as a record of optional account changes does.</summary>
public struct OptionalChange
{
    /// <summary>The new nonce, when it changed.</summary>
    public uint? Nonce;

    /// <summary>A plain field after the nullable one.</summary>
    public int Index;
}

/// <summary>
/// <c>Nullable&lt;T&gt;</c> over integers and Booleans: construction, <c>HasValue</c>, <c>Value</c> and both
/// <c>GetValueOrDefault</c> overloads.
/// </summary>
public static class Nullables
{
    /// <summary>A value when the argument passes the threshold, else <c>-1</c>.</summary>
    public static int Conditional(int value)
    {
        int? held = value > 3 ? value : null;
        return held.HasValue ? held.Value : -1;
    }

    /// <summary>Stores a nonce in a struct field and reads it back with its default.</summary>
    public static uint Field(uint nonce, bool set)
    {
        OptionalChange change = default;
        if (set) change.Nonce = nonce;
        change.Index = 7;
        return (change.Nonce ?? 5) + (uint)change.Index;
    }

    /// <summary>Constructs a local in place and reads it with <c>GetValueOrDefault()</c>.</summary>
    public static ulong InPlace(ulong value)
    {
        ulong? held = value;
        return held.GetValueOrDefault() ^ 1;
    }

    /// <summary>
    /// Constructs nullable locals in place in a body without zeroed locals, so the padding of <c>int?</c> stays
    /// uninitialized.
    /// </summary>
    [SkipLocalsInit]
    public static int Uninitialized(int value, bool flag)
    {
        int? held = value;
        bool? present = flag;
        return held.GetValueOrDefault() + (present.GetValueOrDefault() ? 1 : 0);
    }

    /// <summary>Reads <c>Value</c> of an empty nullable, which throws.</summary>
    public static short Empty(bool fill, short value)
    {
        short? held = fill ? value : null;
        return held.Value;
    }

    /// <summary>A nullable Boolean and a nullable signed byte read back together.</summary>
    public static int Narrow(bool flag, sbyte value, bool present)
    {
        bool? maybeFlag = present ? flag : null;
        sbyte? maybeValue = present ? value : null;
        return (maybeFlag.GetValueOrDefault() ? 1000 : 0) + maybeValue.GetValueOrDefault((sbyte)-9);
    }
}
