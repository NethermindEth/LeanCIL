using System.Threading;

namespace MonitorExample;

public static class MonitorCalls
{
    public static void Enter(object sync) => Monitor.Enter(sync);

    public static void EnterWithFlag(object sync, ref bool taken) => Monitor.Enter(sync, ref taken);

    public static void Exit(object sync) => Monitor.Exit(sync);

    public static bool IsEntered(object sync) => Monitor.IsEntered(sync);

    public static bool TryEnter(object sync) => Monitor.TryEnter(sync);

    public static void TryEnterWithFlag(object sync, ref bool taken) => Monitor.TryEnter(sync, ref taken);

    public static bool TryEnterMilliseconds(object sync, int timeout) => Monitor.TryEnter(sync, timeout);

    public static void TryEnterMillisecondsWithFlag(object sync, int timeout, ref bool taken) =>
        Monitor.TryEnter(sync, timeout, ref taken);

    public static bool Wait(object sync) => Monitor.Wait(sync);

    public static bool WaitMilliseconds(object sync, int timeout) => Monitor.Wait(sync, timeout);

    public static bool WaitExitContext(object sync, int timeout, bool exitContext) =>
        Monitor.Wait(sync, timeout, exitContext);

    public static void Pulse(object sync) => Monitor.Pulse(sync);

    public static void PulseAll(object sync) => Monitor.PulseAll(sync);

    public static long ContentionCount() => Monitor.LockContentionCount;
}
