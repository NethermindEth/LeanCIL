namespace Examples;

public static class InitializedTypes
{
    public static readonly ulong Constant = 42;
    public static ulong Add(ulong x, ulong y) => unchecked(x + y);
    public static ulong ReadConstant() => Constant;
    public static ulong CallHelper(ulong x) => InitializedHelper.Identity(x);
}

public static class InitializedHelper
{
    public static readonly ulong Constant = 7;
    public static ulong Identity(ulong x) => x;
}

public struct InitializedValue
{
    public static readonly ulong Constant = 1;
    public ulong Value;
    public static ulong Read(ref InitializedValue value) => value.Value;
}

/// <summary>
/// Static properties initialized to fresh instances of field-less classes, as <c>static T P { get; } = new();</c>
/// compiles.
/// Its static constructor only stores those instances into its own readonly backing fields, which no extracted method
/// reads, so its methods extract without an initialization assumption.
/// </summary>
public static class FreshSingletons
{
    public static SingletonMarker Marker { get; } = new();

    public static SingletonTag<ulong> Tag { get; } = new();

    public static ulong Twice(ulong x) => unchecked(x * 2);
}

/// <summary>A class with no fields, so creating it has no effect.</summary>
public sealed class SingletonMarker;

/// <summary>A generic class with no fields, so creating any instantiation of it has no effect.</summary>
public sealed class SingletonTag<T>;
