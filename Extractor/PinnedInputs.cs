using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

/// <summary>Instruction operands that validation replaced in pinned modules, in the order it replaced them.</summary>
internal sealed class OperandRewrites
{
    readonly List<(Instruction Instruction, object Operand)> originals = [];

    internal void Replace(Instruction instruction, object operand)
    {
        originals.Add((instruction, instruction.Operand));
        instruction.Operand = operand;
    }

    // An instruction can be replaced twice, so its first operand is restored last.
    internal void Restore()
    {
        for (var index = originals.Count - 1; index >= 0; index--)
            originals[index].Instruction.Operand = originals[index].Operand;
        originals.Clear();
    }
}

/// <summary>
/// The pinned modules and symbols that one request extracts from. A batch keeps them for its next request on the
/// same assembly and references, so disposal leaves them as the request found them.
/// </summary>
internal sealed class PinnedInputs(string assemblyPath, Program.ExtractionBatch.AssemblySnapshot image,
    IReadOnlyList<PinnedAssemblies.Source> references, Program.ExtractionBatch? batch) : IDisposable
{
    (string? Origin, string? Notice)? symbols;

    internal PinnedAssemblies Pins { get; } = new(image, references, batch);

    internal OperandRewrites Rewrites { get; } = new();

    /// <summary>Whether these are the inputs that pinning the arguments again would read.</summary>
    internal bool Serves(string path, string hash, IReadOnlyList<PinnedAssemblies.Source> sources) =>
        path == assemblyPath && hash == Pins.SelectedPin.Sha256 && sources.Count == Pins.References.Count &&
        sources.Zip(Pins.References).All(pair => Path.GetFullPath(pair.First.Path) == pair.Second.Path &&
            (pair.First.ExpectedSha256 ?? pair.Second.Pin.Sha256) == pair.Second.Pin.Sha256);

    /// <summary>Attaches the selected assembly's matching PDB, or says in the notice why it was not read.</summary>
    internal string? ReadSymbols(out string? notice)
    {
        if (symbols is not { } read)
        {
            var origin = Symbols.Read(Pins.Selected, assemblyPath, out var reason,
                batch is null ? null : batch.ReadPdb, image.Bytes);
            symbols = read = (origin, reason);
        }
        notice = read.Notice;
        return read.Origin;
    }

    // Symbols that failed to attach leave the module half read, so only inputs with symbols settled are kept.
    public void Dispose()
    {
        if (batch is null || symbols is null)
        {
            Pins.Dispose();
            return;
        }
        Rewrites.Restore();
        Pins.Deactivate();
        batch.Keep(this);
    }
}
