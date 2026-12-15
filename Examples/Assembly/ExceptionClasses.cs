using System;

namespace Examples;

/// <summary>A reader fault: a pinned class over System.Exception whose constructor forwards its message.</summary>
public sealed class ReaderException : Exception
{
    public ReaderException(string message) : base(message) { }
}

public static class ExceptionClasses
{
    /// <summary>The value, or a <see cref="ReaderException"/> when it does not fit a byte.</summary>
    public static uint Checked(uint value)
    {
        if (value > byte.MaxValue) throw new ReaderException("value does not fit a byte");
        return value;
    }

    /// <summary>The value, or a <see cref="ReaderException"/> whose message formats it when it does not fit a byte.</summary>
    public static uint CheckedFormatted(uint value)
    {
        if (value > byte.MaxValue) throw new ReaderException($"value {value} does not fit a byte");
        return value;
    }
}
