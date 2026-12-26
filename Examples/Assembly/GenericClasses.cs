namespace Examples;

// Instance members of a closed generic class are specialized at its type arguments, so a runtime
// type test on an argument folds for each instantiation and a static abstract member resolves.
public interface IScaleMode
{
    static abstract ulong Factor { get; }
}

public readonly struct WideMode : IScaleMode
{
    public static ulong Factor => 8;
}

public readonly struct NarrowMode : IScaleMode
{
    public static ulong Factor => 4;
}

public sealed class Scaler<TMode> where TMode : struct, IScaleMode
{
    /// <summary>Shifts for the wide mode and multiplies by the mode's factor otherwise.</summary>
    public ulong Scale(ulong value) => typeof(TMode) == typeof(WideMode) ? Shift(value) : value * TMode.Factor;

    /// <summary>Calls another instance member of the same instantiation on the same receiver.</summary>
    public ulong ScaleTwice(ulong value) => Scale(Scale(value));

    /// <summary>Returns the value unscaled when both modes agree.</summary>
    public ulong Match<TOther>(ulong value) where TOther : struct, IScaleMode =>
        typeof(TOther) == typeof(TMode) ? value : Scale(value);

    static ulong Shift(ulong value) => value << 3;
}

// A field of a closed generic class type holds an object reference its holder never reads through.
public sealed class ScalerHolder
{
    public Scaler<WideMode>? Wide;

    public Scaler<NarrowMode>? Narrow;

    /// <summary>Scales through both held instances; a null instance throws at its callvirt.</summary>
    public static ulong Through(ScalerHolder holder, ulong value) =>
        holder.Wide!.Scale(value) + holder.Narrow!.Match<NarrowMode>(value);

    /// <summary>A closed generic class is admitted as a receiver only, not as a parameter type.</summary>
    public static ulong Pass(Scaler<WideMode> scaler, ulong value) => scaler.Scale(value);
}

// The heap model locates fields of non-generic classes only.
public sealed class Tally<T> where T : struct
{
    public ulong Count;

    public ulong Read() => Count;
}

// Closed generic class instances are supplied by callers, never constructed.
public static class GenericClassConstruction
{
    public static ulong Construct(ulong value) => new Scaler<WideMode>().Scale(value);
}

// Virtual dispatch selects among non-generic classes only.
public class Shaped<T> where T : struct
{
    public virtual ulong Size(ulong value) => value;
}
