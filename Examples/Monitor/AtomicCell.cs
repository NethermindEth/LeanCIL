using System.Threading;

namespace ExternalExample;

public sealed class AtomicCell
{
    private int value;

    public int Read() => Volatile.Read(ref this.value);

    public static int ReadFresh() => new AtomicCell().Read();

    public ref int Address() => ref this.value;

    public int CompareExchange(int replacement, int expected) =>
        Interlocked.CompareExchange(ref this.value, replacement, expected);

    public int IncrementIfUnchanged() =>
        Interlocked.CompareExchange(ref this.value, this.value + 1, this.value);
}

public sealed class ObjectCell
{
    private object value;

    public void CopyFrom(ObjectCell other) => this.value = other.value;

    public object Read() => this.value;
}
