using System.Runtime.CompilerServices;
using Mono.Cecil;

namespace Nethermind.LeanCIL;

/// <summary>A module's type definitions, including nested ones, by full name and in metadata order.</summary>
internal static class NamedTypes
{
    // Extraction replaces operands in method bodies but never adds, removes or renames a type.
    static readonly ConditionalWeakTable<ModuleDefinition, ILookup<string, TypeDefinition>> byModule = new();

    internal static ILookup<string, TypeDefinition> Of(ModuleDefinition module) => byModule.GetValue(module,
        static module => module.GetTypes().ToLookup(type => type.FullName, StringComparer.Ordinal));
}
