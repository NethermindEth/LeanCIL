using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

internal static partial class Program
{
    /// <summary>
    /// The evidence inputs of a scalar arithmetic leaf with no assumptions or imports. Equal keys let watch
    /// retain an earlier result with its original assembly identity. A new verification needs a fresh manifest.
    /// </summary>
    internal static string? WatchLeafKey(string assembly, string method, ExtractionBatch batch)
    {
        try
        {
            using var pins = new PinnedAssemblies(batch.ReadAssembly(assembly), [], batch);
            using var scope = EnumTypes.BeginScope();
            var module = pins.Selected;
            var origin = Symbols.Read(module, assembly, out var notice, batch.ReadPdb);
            if (notice is not null) return null;
            var entry = MethodSelector.Resolve(module, method);
            if (!ArithmeticLeaf(entry)) return null;
            var admitted = MetadataValidation.Validate(module, pins.SelectedPin.Identity, method,
                FeatureProfile.Scalar);
            if (admitted.Length != 1 || admitted[0] != entry) return null;

            // The emitter reads the untouched definition and numbers heap entries within its own slice.
            var original = pins.Original(module);
            if (original.LookupToken(entry.MetadataToken) is not MethodDefinition definition ||
                !ArithmeticLeaf(definition) || definition.FullName != entry.FullName ||
                original.TypeSystem.Object.Resolve() is null) return null;
            var slices = new MetadataSlices(pins);
            var (rows, assemblies) = slices.Method(definition, [], classOwner: false, []);
            if (assemblies is not [0] || slices.TypeReferences.Any()) return null;
            var inputs = JsonSerializer.SerializeToUtf8Bytes(new
            {
                pins.SelectedPin.Identity,
                assemblyMetadata = slices.AssemblyBlock(module),
                owner = LayoutEvidence.Identity(definition.DeclaringType),
                signature = definition.FullName,
                token = definition.MetadataToken.ToUInt32(),
                rows,
                body = pins.Body(definition).Bytes,
                symbols = origin is null ? null :
                    global::Program.EditorSymbols(Symbols.Emit(admitted, origin, null, out _))
            });
            return Convert.ToHexStringLower(SHA256.HashData(inputs));
        }
        catch (Exception error) when (error is not (OutOfMemoryException or OperationCanceledException))
        {
            // Ordinary extraction owns the diagnostic for an unreadable image or a rejected selection.
            return null;
        }
    }

    // A straight-line expression reads only its arguments and integer constants and ends with one return.
    static bool ArithmeticLeaf(MethodDefinition method)
    {
        var owner = method.DeclaringType;
        if (!owner.IsClass || !owner.IsAbstract || !owner.IsSealed || owner.IsNested || owner.HasGenericParameters ||
            owner.HasFields || owner.Methods.Any(candidate => candidate.IsConstructor) ||
            owner.BaseType is not { FullName: "System.Object" } parent ||
            !RuntimeModels.ExactScope(parent, PlatformAssemblies.SystemRuntime)) return false;
        if (!method.IsStatic || method.HasGenericParameters || !method.HasBody ||
            !Integer(method.ReturnType) || method.Parameters.Any(parameter => !Integer(parameter.ParameterType)))
            return false;
        var body = method.Body;
        if (body.HasExceptionHandlers || body.HasVariables || body.LocalVarToken.ToUInt32() != 0) return false;
        var code = body.Instructions;
        return code.Count > 0 && code[^1].OpCode.Code == Code.Ret && code.Take(code.Count - 1).All(site =>
            MethodArguments.LoadIndex(method, site) is { } index && index < method.Parameters.Count ||
            site.OpCode.Code is >= Code.Ldc_I4_M1 and <= Code.Ldc_I8 or
                Code.Conv_I4 or Code.Conv_U4 or Code.Conv_I8 or Code.Conv_U8 or
                Code.Add or Code.Sub or Code.Mul or Code.And or Code.Or or Code.Xor or Code.Neg or Code.Not);

        static bool Integer(TypeReference type) =>
            ContractMethodMetadata.Primitive(type) && GenericEvidence.RuntimePrimitive(type) is not null;
    }
}
