using System.Threading;

namespace MonitorExample;

/// <summary>Compiled callers for the ownership and cleanup proofs.</summary>
public static class MonitorCalls
{
    /// <summary>Release the lock whether division succeeds or throws.</summary>
    public static int Divide(object gate, int divisor)
    {
        lock (gate)
        {
            return 12 / divisor;
        }
    }

    /// <summary>Acquire the lock using the caller's writable flag.</summary>
    public static void EnterWithFlag(object gate, ref bool taken) => Monitor.Enter(gate, ref taken);

    /// <summary>Release one level of ownership.</summary>
    public static void Exit(object gate) => Monitor.Exit(gate);
}
