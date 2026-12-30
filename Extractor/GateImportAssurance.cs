partial class Program
{
    /// <summary>
    /// Published contracts the caller uses and unproved premises anywhere in their dependency graph or in
    /// the caller. Only a complete set of local premises can be discharged by other rows in this result.
    /// </summary>
    sealed record GateImportAssurance(string[] published, string[] assumed, bool locallyComposed = false);

    /// <summary>The contract identities in the checked report, including inherited and interface assumptions.</summary>
    static GateImportAssurance? ImportAssurance(Report? report)
    {
        if (report is not { imports: { } imports, interfaceContracts: { } interfaces, contractImports: { } premises } ||
            premises.Length != imports.Length + interfaces.Length) return null;
        bool hasAssumptions = interfaces.Length > 0 ||
            imports.Any(slot => slot.assumption is not null || slot.assumedContracts is { Length: > 0 });
        if (hasAssumptions != (report.assumedContracts is { Length: > 0 })) return null;
        // A published export can itself depend on an assumption. Only a directly assumed slot has its own.
        var published = imports.Where(slot => slot.assumption is null).Select(slot => slot.identity);
        var assumed = (report.assumedContracts ?? []).Select(contract => contract.Identity);
        return new([.. published], [.. assumed.Distinct(StringComparer.Ordinal)]);
    }
}
