using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

internal static class ArrayPools
{
    private const string OwnerName = "System.Buffers.ArrayPool`1";

    internal static bool Reference(TypeReference type)
    {
        if (type is not GenericInstanceType { GenericArguments.Count: 1, IsValueType: false } owner ||
            owner.ElementType.IsValueType || owner.ElementType.FullName != OwnerName ||
            !RuntimeModels.ExactScope(owner.ElementType, PlatformAssemblies.SystemRuntime) ||
            Arrays.Primitive(owner.GenericArguments[0]) is null)
        {
            return false;
        }

        RuntimeModels.ValidateTypeIdentity(type, type.Module);
        return true;
    }

    internal static bool CallModel(MethodReference method, Code code)
    {
        if (!Reference(method.DeclaringType) || method.ExplicitThis || method.HasGenericParameters ||
            method is GenericInstanceMethod || method.CallingConvention != MethodCallingConvention.Default)
        {
            return false;
        }

        var parameters = method.Parameters;
        var result = method.ReturnType;
        var supported = method.Name switch
        {
            "get_Shared" => code == Code.Call && !method.HasThis && parameters.Count == 0 &&
                result is GenericInstanceType { GenericArguments.Count: 1, IsValueType: false } returned &&
                !returned.ElementType.IsValueType && returned.ElementType.FullName == OwnerName &&
                RuntimeModels.ExactScope(returned.ElementType, PlatformAssemblies.SystemRuntime) &&
                OwnerElement(returned.GenericArguments[0]),
            "Rent" => code == Code.Callvirt && method.HasThis &&
                parameters is [{ ParameterType.MetadataType: MetadataType.Int32 }] && OwnerArray(result),
            "Return" => code == Code.Callvirt && method.HasThis && result.MetadataType == MetadataType.Void &&
                parameters.Count == 2 && OwnerArray(parameters[0].ParameterType) &&
                parameters[1].ParameterType.MetadataType == MetadataType.Boolean,
            _ => false
        };
        if (!supported)
        {
            return false;
        }

        RuntimeModels.ValidateSignature(method);
        return true;
    }

    private static bool OwnerArray(TypeReference type) =>
        type is ArrayType { IsVector: true } array && OwnerElement(array.ElementType);

    private static bool OwnerElement(TypeReference type) =>
        type is GenericParameter { Type: GenericParameterType.Type, Position: 0 };
}
