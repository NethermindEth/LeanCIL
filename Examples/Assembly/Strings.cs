namespace Examples;

/// <summary>A counter with a label: the label is a string the model holds, compares and tests for null.</summary>
public sealed class Labelled
{
    /// <summary>The count.</summary>
    public ulong Count;

    /// <summary>The label, or null.</summary>
    public string? Label;
}

/// <summary>Each closed type has its own cached delegate and its own state type.</summary>
public static class GenericStrings<T> where T : unmanaged
{
    private struct State
    {
        internal char Fill;
    }

    public static string Repeat(int count, char fill) =>
        string.Create(count, new State { Fill = fill }, static (characters, state) => characters.Fill(state.Fill));
}

/// <summary>
/// Strings as opaque references: they are passed, returned, stored, compared by identity and tested for null.
/// Literals and <c>string.Empty</c> load the interned instance of their text.
/// <c>new string(char, int)</c> creates one, and so does <c>string.Create</c>, whose callback writes its characters.
/// Nothing else reads or writes their characters.
/// </summary>
public static class Strings
{
    /// <summary>The first label when <paramref name="first"/> holds, otherwise the second.</summary>
    public static string? Pick(bool first, string? left, string? right)
    {
        string? chosen = right;
        if (first) chosen = left;
        return chosen;
    }

    /// <summary>Whether two labels are the same string instance, or both absent.</summary>
    public static bool SameLabel(string? left, string? right) => ReferenceEquals(left, right);

    /// <summary>Whether two loads of one literal are the same string instance; literals are interned.</summary>
    public static bool SameText() => ReferenceEquals("x", "x");

    /// <summary>The label, or the literal "none" when it is absent.</summary>
    public static string OrNone(string? label) => label ?? "none";

    /// <summary>The empty string, which is the interned empty literal.</summary>
    public static string Empty() => string.Empty;

    /// <summary>A run of <paramref name="count"/> stars, empty for zero; a negative count throws.</summary>
    public static string Stars(int count) => new string('*', count);

    /// <summary>
    /// A run of <paramref name="count"/> copies of <paramref name="fill"/> that a callback writes into the new string.
    /// It is empty for zero, and a negative count throws.
    /// </summary>
    public static string Repeat(int count, char fill) =>
        string.Create(count, fill, static (characters, value) => characters.Fill(value));

    /// <summary>Replaces the label of <paramref name="item"/> and returns the label it held.</summary>
    public static string? Relabel(Labelled item, string? label)
    {
        var previous = item.Label;
        item.Label = label;
        return previous;
    }
}
