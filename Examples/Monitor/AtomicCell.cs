using System.Threading;

namespace MonitorExample;

/// <summary>Two separate integer fields distinguish a selected field from its neighbour.</summary>
public sealed class AtomicCell
{
    /// <summary>The first field must survive writes to the selected second field.</summary>
    public int Neighbour;
    private int value;

    /// <summary>Read the selected field.</summary>
    public int Read() => Volatile.Read(ref value);

    /// <summary>Read a newly allocated cell through a managed caller.</summary>
    public static int ReadFresh() => new AtomicCell().Read();

    /// <summary>Replace a matching field and return its previous value.</summary>
    public int CompareExchange(int replacement, int expected) =>
        Interlocked.CompareExchange(ref value, replacement, expected);

    /// <summary>Evaluate the two arguments while retaining the field identity.</summary>
    public int IncrementIfUnchanged() => Interlocked.CompareExchange(ref value, value + 1, value);

    /// <summary>A symbolic field operand cannot escape through a return.</summary>
    public ref int Address() => ref value;

    /// <summary>A general byref lacks a receiver and field identity.</summary>
    public static int ReadReference(ref int location) => Volatile.Read(ref location);

    /// <summary>A selected read grants no access to an address returned later in the same method.</summary>
    public ref int ReadThenAddress()
    {
        _ = Volatile.Read(ref value);
        return ref value;
    }
}
