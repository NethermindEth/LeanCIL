using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

/// <summary>
/// <c>System.Collections.Generic.List&lt;T&gt;</c> over a primitive scalar <c>T</c>, whose members the checked
/// interpreter runs as runtime models on a heap side table instead of extracting CoreLib's bodies.
/// </summary>
internal static class Lists
{
    private const string OwnerName = "System.Collections.Generic.List`1";

    /// <summary>
    /// Whether <paramref name="type"/> is the exact closed <c>List&lt;T&gt;</c> of a primitive scalar.
    /// </summary>
    internal static bool Reference(TypeReference type)
    {
        if (type is not GenericInstanceType { GenericArguments.Count: 1, IsValueType: false } owner ||
            owner.ElementType.IsValueType || owner.ElementType.FullName != OwnerName ||
            !RuntimeModels.ExactScope(owner.ElementType, PlatformAssemblies.SystemCollections) ||
            Arrays.Primitive(owner.GenericArguments[0]) is null)
        {
            return false;
        }

        RuntimeModels.ValidateTypeIdentity(type, type.Module);
        return true;
    }

    /// <summary>
    /// Whether the call is one of the modelled members: the parameterless and capacity constructors under
    /// <c>newobj</c>, and <c>Count</c>, <c>Add</c>, the indexer and <c>Clear</c> under <c>callvirt</c>.
    /// </summary>
    internal static bool CallModel(MethodReference method, Code code)
    {
        if (!Reference(method.DeclaringType) || !method.HasThis || method.ExplicitThis ||
            method.HasGenericParameters || method is GenericInstanceMethod ||
            method.CallingConvention != MethodCallingConvention.Default)
        {
            return false;
        }

        var parameters = method.Parameters;
        var result = method.ReturnType.MetadataType;
        var supported = method.Name switch
        {
            ".ctor" => code == Code.Newobj && result == MetadataType.Void &&
                parameters is [] or [{ ParameterType.MetadataType: MetadataType.Int32 }],
            "get_Count" => code == Code.Callvirt && parameters.Count == 0 && result == MetadataType.Int32,
            "Add" => code == Code.Callvirt && result == MetadataType.Void &&
                parameters is [{ ParameterType: var item }] && OwnerElement(item),
            "get_Item" => code == Code.Callvirt && OwnerElement(method.ReturnType) &&
                parameters is [{ ParameterType.MetadataType: MetadataType.Int32 }],
            "set_Item" => code == Code.Callvirt && result == MetadataType.Void &&
                parameters is [{ ParameterType.MetadataType: MetadataType.Int32 }, { ParameterType: var value }] &&
                OwnerElement(value),
            "Clear" => code == Code.Callvirt && parameters.Count == 0 && result == MetadataType.Void,
            _ => false
        };
        if (!supported)
        {
            return false;
        }

        RuntimeModels.ValidateSignature(method);
        return true;
    }

    private static bool OwnerElement(TypeReference type) =>
        type is GenericParameter { Type: GenericParameterType.Type, Position: 0 };
}
