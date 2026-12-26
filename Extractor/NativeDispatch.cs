using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// The profile can change which calli sites are live, even in the same method definition.
internal sealed class NativeDispatch
{
    readonly Mono.Cecil.CallSite? signature;
    readonly HashSet<int> pointerLocals = [];

    internal NativeDispatch(MethodDefinition method, IReadOnlySet<Instruction> reachable)
    {
        foreach (var instruction in method.Body.Instructions)
        {
            if (instruction.OpCode.Code != Code.Calli || !reachable.Contains(instruction)) continue;
            var site = (Mono.Cecil.CallSite)instruction.Operand;
            signature ??= site;
            if (!ManagedPointers.SameSignature(signature, site))
            {
                signature = null;
                return;
            }

            var previous = instruction.Previous;
            if (previous?.OpCode.Code == Code.Tail && reachable.Contains(previous)) previous = previous.Previous;
            if (previous is null || !reachable.Contains(previous)) continue;
            if (previous.OpCode.Code is Code.Ldloc or Code.Ldloc_S or Code.Ldloc_0 or Code.Ldloc_1 or
                Code.Ldloc_2 or Code.Ldloc_3) pointerLocals.Add(FeatureConstants.Local(previous));
        }
    }

    internal LocalKind? Kind(TypeReference type, int? local = null)
    {
        if (signature is null) return null;
        var table = type is PointerType pointer && Native(pointer.ElementType);
        if (!table && !(local is { } index && pointerLocals.Contains(index) && Native(type))) return null;
        var evidence = new CallableSignature(signature);
        return table ? new LocalKind.MethodTable(evidence) : new LocalKind.MethodPointer(evidence);
    }

    static bool Native(TypeReference type) => type.MetadataType is MetadataType.IntPtr or MetadataType.UIntPtr;
}
