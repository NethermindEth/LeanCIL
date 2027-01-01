using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

/// <summary>The stack effects the extractor's evaluation-stack walkers share.</summary>
internal static class StackEffects
{
    /// <summary>Catch and filter handlers receive the thrown exception. Finally and fault start empty.</summary>
    internal static bool ReceivesException(ExceptionHandler handler) =>
        handler.HandlerType is ExceptionHandlerType.Catch or ExceptionHandlerType.Filter;

    /// <summary>The number of values an opcode with a fixed pop behaviour removes; null for a variable one.</summary>
    internal static int? FixedPops(OpCode opcode) => opcode.StackBehaviourPop switch
    {
        StackBehaviour.Pop0 => 0,
        StackBehaviour.Pop1 or StackBehaviour.Popi or StackBehaviour.Popref => 1,
        StackBehaviour.Pop1_pop1 or StackBehaviour.Popi_pop1 or StackBehaviour.Popi_popi or
            StackBehaviour.Popi_popi8 or StackBehaviour.Popi_popr4 or StackBehaviour.Popi_popr8 or
            StackBehaviour.Popref_pop1 or StackBehaviour.Popref_popi => 2,
        StackBehaviour.Popi_popi_popi or StackBehaviour.Popref_popi_popi or StackBehaviour.Popref_popi_popi8 or
            StackBehaviour.Popref_popi_popr4 or StackBehaviour.Popref_popi_popr8 or
            StackBehaviour.Popref_popi_popref => 3,
        _ => null
    };
}
