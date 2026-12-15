namespace Nethermind.LeanCIL;

/// <summary>Resolves an <c>--assume-initialized</c> name to the one pinned assembly that declares the type.</summary>
internal static class InitializationNames
{
    const string Separator = ", ";

    /// <summary>A pinned assembly: its full identity, simple name, whether it is the selected one, and the full
    /// names of its types that have a static constructor.</summary>
    internal sealed record Home(string Identity, string SimpleName, bool Selected, IReadOnlyCollection<string> Types);

    /// <summary>The name <c>--assume-initialized</c> gives a type: its full name in the selected assembly,
    /// otherwise qualified by the simple name of the pinned reference that declares it.</summary>
    internal static string Of(string typeName, string simpleName, bool selected) =>
        selected ? typeName : typeName + Separator + simpleName;

    /// <summary>A resolved name: the full identity of the declaring assembly and the type's name there.</summary>
    internal sealed record Target(string Identity, string TypeName);

    /// <summary>The assembly that declares the named type, and its type name there. A pinned reference's type may
    /// also be qualified by the reference's full identity, which tells apart two pins with one simple name.</summary>
    /// <exception cref="InvalidDataException">No pinned assembly, or more than one, declares the name.</exception>
    internal static Target Resolve(string name, IEnumerable<Home> homes)
    {
        Target[] matches = [.. homes.SelectMany(home => home.Types
            .Where(type => Of(type, home.SimpleName, home.Selected) == name ||
                !home.Selected && type + Separator + home.Identity == name)
            .Select(type => (home, type)))
            .Select(match =>
            {
                // A selected-assembly name holding the separator would read as a qualified reference name.
                if (match.home.Selected && match.type.Contains(Separator, StringComparison.Ordinal))
                    throw new InvalidDataException("Initialization assumption names a type whose name holds " +
                        $"\"{Separator}\": {name}");
                return new Target(match.home.Identity, match.type);
            })];
        return matches.Length switch
        {
            1 => matches[0],
            0 => throw new InvalidDataException("Initialization assumption must name a type with a static constructor " +
                $"in this assembly, or in a pinned reference as `Namespace.Type, Assembly`: {name}"),
            _ => throw new InvalidDataException(
                $"Initialization assumption names a type of more than one pinned assembly: {name}\n" +
                "  Qualify it with the full identity of the declaring assembly.")
        };
    }
}
