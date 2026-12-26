namespace VeilKindExample;

public sealed class RundownClient
{
    private readonly object sync = new();
    private int active;
    private bool closed;
    private bool signaled;
    private bool failed;

    public bool TryEnter()
    {
        lock (this.sync)
        {
            if (this.closed) return false;
            this.active++;
            return true;
        }
    }

    public void Complete()
    {
        lock (this.sync)
        {
            this.active--;
            this.signaled = this.closed && this.active == 0;
        }
    }

    public void Fail()
    {
        lock (this.sync)
        {
            this.active--;
            this.failed = true;
            this.signaled = this.closed && this.active == 0;
        }
    }

    public void Close()
    {
        lock (this.sync)
        {
            this.closed = true;
            this.signaled = this.active == 0;
        }
    }

    public bool Wait()
    {
        lock (this.sync)
        {
            return this.signaled;
        }
    }
}
