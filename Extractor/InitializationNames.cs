using Mono.Cecil;

namespace Nethermind.LeanCIL;

/// <summary>Resolves caller initialization assumptions against the selected assembly and its pins.</summary>
internal static class InitializationNames
{
    const string Separator = ", ";

    /// <summary>The type or field name reported for a particular definition in the pinned set.</summary>
    internal static string Qualified(string name, ModuleDefinition home, ModuleDefinition selected)
    {
        if (home == selected) return name;
        var assembly = home.Assembly.Name;
        bool ambiguous = PinnedAssemblies.Active?.References.Any(reference =>
            reference.Module != home && reference.Module.Assembly.Name.Name == assembly.Name) == true;
        return name + Separator + (ambiguous ? assembly.FullName : assembly.Name);
    }

    /// <summary>The exact type definitions whose initialization the caller guarantees.</summary>
    internal static HashSet<TypeDefinition> Resolve(ModuleDefinition selected, IReadOnlyCollection<string>? names)
    {
        HashSet<TypeDefinition> initialized = [];
        if (names is not { Count: > 0 }) return initialized;
        var pins = PinnedAssemblies.Active;
        foreach (var name in names)
        {
            int separator = name.IndexOf(Separator, StringComparison.Ordinal);
            string type = separator < 0 ? name : name[..separator];
            ModuleDefinition[] modules = [selected];
            if (separator >= 0)
            {
                // A type spelled like a qualified name must never stand in for a reference's type.
                if (selected.GetType(name) is not null)
                    throw new InvalidDataException("Ambiguous initialization assumption: " + name);
                var qualifier = name[(separator + Separator.Length)..];
                modules = pins?.Selected == selected ? [.. pins.References.Select(reference => reference.Module)
                    .Where(module => module.Assembly.Name.Name == qualifier ||
                        module.Assembly.Name.FullName == qualifier)] : [];
                // A version without a static constructor must not disambiguate a shared assembly name.
                if (modules.Length > 1)
                    throw new InvalidDataException($"Ambiguous initialization assumption: {name}\n" +
                        "  Qualify it with the full identity of the declaring assembly.");
            }
            TypeDefinition[] matches = [.. modules.SelectMany(module => module.GetTypes())
                .Where(candidate => candidate.FullName == type)];
            if (matches.Length > 1)
                throw new InvalidDataException("Ambiguous initialization assumption: " + name);
            if (matches.Length == 0 || !matches[0].Methods.Any(method => method.IsConstructor && method.IsStatic))
                throw new InvalidDataException("Initialization assumption must name a type with a static " +
                    $"constructor in this assembly, or in a pinned reference as `Namespace.Type, Assembly`: {name}");
            if (!initialized.Add(matches[0]))
                throw new InvalidDataException("Duplicate initialization assumption: " + name);
        }
        return initialized;
    }
}
