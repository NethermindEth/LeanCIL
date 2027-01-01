using System.Runtime.CompilerServices;

/// <summary>Reports a failing standalone fixture to its parent process.</summary>
internal static partial class FixtureFailures
{
    const int Failure = 1;

    // Verification fixtures own private working directories. Exit skips their finally blocks.
    static partial void RemoveScratchDirectories();

    [ModuleInitializer]
    internal static void Install()
    {
        if (System.Reflection.Assembly.GetEntryAssembly() != typeof(FixtureFailures).Assembly) return;
        AppDomain.CurrentDomain.UnhandledException += Report;
    }

    // Entry-point throws bypass ExceptionHandling.SetUnhandledExceptionHandler. At this point the
    // process is terminating. Exit after printing the stack so Windows does not report a runtime crash.
    static void Report(object sender, UnhandledExceptionEventArgs failure)
    {
        if (!failure.IsTerminating) return;
        try
        {
            // The harness reads pipes as UTF-8. An attached Windows terminal may use a different code page.
            var encoding = Console.IsErrorRedirected ? null : Console.OutputEncoding;
            using var error = new StreamWriter(Console.OpenStandardError(), encoding);
            error.WriteLine(failure.ExceptionObject);
        }
        catch
        {
            // A broken exception formatter or closed stderr must not turn a test failure into a crash.
        }
        try { RemoveScratchDirectories(); }
        finally { Environment.Exit(Failure); }
    }
}
