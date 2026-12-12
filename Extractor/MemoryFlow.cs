using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

/// <summary>
/// Rejects a body that passes a value between memory and span storage. Lean stores a <c>Memory&lt;byte&gt;</c> or
/// <c>ReadOnlyMemory&lt;byte&gt;</c> as the byte view its <c>Span</c> gives, so it cannot tell one from a byte span
/// of the same access, while the CLR lays the two out differently.
/// </summary>
internal static class MemoryFlow
{
    static readonly string[] memoryHeads = ["System.Memory`1", "System.ReadOnlyMemory`1"];
    static readonly string[] viewHeads = [.. memoryHeads, "System.Span`1", "System.ReadOnlySpan`1"];

    /// <summary>
    /// Follows every path through a body that names a memory type and requires each value a memory or span slot,
    /// parameter, receiver or return receives to have that exact type when either side is a memory.
    /// </summary>
    /// <remarks>
    /// Each stack entry is the full name of its span or memory type, prefixed by <c>&amp;</c> for an address, or
    /// null for any other value. Paths that join with different entries are refused, as no valid body does that.
    /// </remarks>
    internal static void Validate(MethodDefinition method)
    {
        if (!method.HasBody || method.Body.Instructions.Count == 0 || !Mentions(method)) return;
        var states = new Dictionary<Instruction, List<string?>>();
        var pending = new Stack<Instruction>();

        void Enter(Instruction target, List<string?> stack)
        {
            if (!states.TryGetValue(target, out var known))
            {
                states.Add(target, [.. stack]);
                pending.Push(target);
            }
            else if (!known.SequenceEqual(stack))
                throw new InvalidDataException($"Unsupported stack join of a memory or span value: {target}");
        }

        Enter(method.Body.Instructions[0], []);
        foreach (var handler in method.Body.ExceptionHandlers)
        {
            Enter(handler.HandlerStart, handler.HandlerType is ExceptionHandlerType.Catch or
                ExceptionHandlerType.Filter ? [null] : []);
            if (handler.FilterStart is { } filter) Enter(filter, [null]);
        }
        while (pending.TryPop(out var site))
        {
            var stack = new List<string?>(states[site]);
            foreach (var (target, successor) in Step(method, site, stack)) Enter(target, successor);
        }
    }

    // The successors of one instruction with the stack each receives.
    static IEnumerable<(Instruction, List<string?>)> Step(MethodDefinition method, Instruction site,
        List<string?> stack)
    {
        string? Pop()
        {
            if (stack.Count == 0) throw new InvalidDataException($"Stack underflow: {site}");
            var top = stack[^1];
            stack.RemoveAt(stack.Count - 1);
            return top;
        }
        void Expect(TypeReference type) => Agree(site, Tag(type), Pop());

        var code = site.OpCode.Code;
        switch (code)
        {
            case Code.Ldarg_0 or Code.Ldarg_1 or Code.Ldarg_2 or Code.Ldarg_3 or Code.Ldarg or Code.Ldarg_S:
                stack.Add(Tag(MethodArguments.Type(method, MethodArguments.LoadIndex(method, site)!.Value)));
                break;
            case Code.Ldarga or Code.Ldarga_S:
                stack.Add(Address(MethodArguments.Type(method, Argument(method, site))));
                break;
            case Code.Starg or Code.Starg_S:
                Expect(MethodArguments.Type(method, Argument(method, site)));
                break;
            case Code.Ldloc_0 or Code.Ldloc_1 or Code.Ldloc_2 or Code.Ldloc_3 or Code.Ldloc or Code.Ldloc_S:
                stack.Add(Tag(method.Body.Variables[FeatureConstants.Local(site)].VariableType));
                break;
            case Code.Ldloca or Code.Ldloca_S:
                stack.Add(Address(method.Body.Variables[FeatureConstants.Local(site)].VariableType));
                break;
            case Code.Stloc_0 or Code.Stloc_1 or Code.Stloc_2 or Code.Stloc_3 or Code.Stloc or Code.Stloc_S:
                Expect(method.Body.Variables[FeatureConstants.Local(site)].VariableType);
                break;
            case Code.Dup:
                var duplicated = Pop();
                stack.Add(duplicated);
                stack.Add(duplicated);
                break;
            case Code.Ldobj or Code.Unbox_Any:
                if (code == Code.Ldobj) Expect(new ByReferenceType((TypeReference)site.Operand));
                else Pop();
                stack.Add(Tag((TypeReference)site.Operand));
                break;
            case Code.Stobj:
                Expect((TypeReference)site.Operand);
                Expect(new ByReferenceType((TypeReference)site.Operand));
                break;
            case Code.Initobj:
                Expect(new ByReferenceType((TypeReference)site.Operand));
                break;
            case Code.Cpobj:
                Expect(new ByReferenceType((TypeReference)site.Operand));
                Expect(new ByReferenceType((TypeReference)site.Operand));
                break;
            case Code.Box:
                Expect((TypeReference)site.Operand);
                stack.Add(null);
                break;
            case Code.Unbox:
                Pop();
                stack.Add(Address((TypeReference)site.Operand));
                break;
            case Code.Ldfld or Code.Ldflda:
                var loaded = (FieldReference)site.Operand;
                Expect(loaded.DeclaringType);
                stack.Add(code == Code.Ldfld ? Tag(FieldType(loaded)) : Address(FieldType(loaded)));
                break;
            case Code.Stfld:
                var stored = (FieldReference)site.Operand;
                Expect(FieldType(stored));
                Expect(stored.DeclaringType);
                break;
            case Code.Ldsfld or Code.Ldsflda:
                var field = (FieldReference)site.Operand;
                stack.Add(code == Code.Ldsfld ? Tag(FieldType(field)) : Address(FieldType(field)));
                break;
            case Code.Stsfld:
                Expect(FieldType((FieldReference)site.Operand));
                break;
            case Code.Ldelem_Any or Code.Ldelema:
                Pop();
                Pop();
                stack.Add(code == Code.Ldelem_Any ? Tag((TypeReference)site.Operand) :
                    Address((TypeReference)site.Operand));
                break;
            case Code.Stelem_Any:
                Expect((TypeReference)site.Operand);
                Pop();
                Pop();
                break;
            case Code.Call or Code.Callvirt or Code.Newobj:
                var callee = (MethodReference)site.Operand;
                foreach (var parameter in CallReturnType.Parameters(callee).Reverse()) Expect(parameter);
                if (code == Code.Newobj) stack.Add(Tag(callee.DeclaringType));
                else
                {
                    if (callee.HasThis) Expect(callee.DeclaringType);
                    if (callee.ReturnType.MetadataType != MetadataType.Void)
                        stack.Add(Tag(CallReturnType.Resolve(callee)));
                }
                break;
            case Code.Calli:
                var signature = (CallSite)site.Operand;
                Pop();
                foreach (var parameter in signature.Parameters.Reverse()) Expect(parameter.ParameterType);
                if (signature.HasThis) Pop();
                if (signature.ReturnType.MetadataType != MetadataType.Void) stack.Add(Tag(signature.ReturnType));
                break;
            case Code.Ret:
                if (method.ReturnType.MetadataType != MetadataType.Void) Expect(method.ReturnType);
                yield break;
            case Code.Leave or Code.Leave_S:
                yield return ((Instruction)site.Operand, []);
                yield break;
            default:
                for (var count = Pops(site); count > 0; count--) Pop();
                if (site.OpCode.StackBehaviourPush is not StackBehaviour.Push0) stack.Add(null);
                break;
        }

        if (site.Operand is Instruction target) yield return (target, [.. stack]);
        if (site.Operand is Instruction[] targets)
            foreach (var branch in targets) yield return (branch, [.. stack]);
        if (site.OpCode.FlowControl is not (FlowControl.Branch or FlowControl.Return or FlowControl.Throw) &&
            site.Next is { } next)
            yield return (next, stack);
    }

    // A value of the expected type, or an address of it, may take the place of the other only when neither is a
    // memory or both are the same type.
    static void Agree(Instruction site, string? expected, string? actual)
    {
        if (expected is null || actual is null) return;
        var (expectedType, actualType) = (expected.TrimStart('&'), actual.TrimStart('&'));
        if (expectedType != actualType && (IsMemory(expectedType) || IsMemory(actualType)))
            throw new InvalidDataException(
                $"Unsupported exchange of a memory and a span: {site}\n  expected {expectedType}, found {actualType}");
    }

    static bool IsMemory(string name) => memoryHeads.Any(head => name.StartsWith(head + "<", StringComparison.Ordinal));

    // The full name of a span or memory type, or of an address of one, with modifiers removed.
    static string? Tag(TypeReference type) => Unmodified(type) switch
    {
        ByReferenceType byReference => Address(byReference.ElementType),
        GenericInstanceType view when viewHeads.Contains(view.ElementType.FullName) => view.FullName,
        _ => null
    };

    static string? Address(TypeReference type) => Tag(type) is { } tag && !tag.StartsWith('&') ? "&" + tag : null;

    static TypeReference Unmodified(TypeReference type) => type switch
    {
        RequiredModifierType required => Unmodified(required.ElementType),
        OptionalModifierType optional => Unmodified(optional.ElementType),
        PinnedType pinned => Unmodified(pinned.ElementType),
        _ => type
    };

    // A field's type closed over the generic arguments of its declaring type.
    static TypeReference FieldType(FieldReference field) =>
        CallReturnType.Resolve(new MethodReference(field.Name, field.FieldType, field.DeclaringType));

    static int Argument(MethodDefinition method, Instruction site) =>
        MethodArguments.Index(method, (ParameterDefinition)site.Operand);

    static int Pops(Instruction site) => site.OpCode.StackBehaviourPop switch
    {
        StackBehaviour.Pop0 => 0,
        StackBehaviour.Pop1 or StackBehaviour.Popi or StackBehaviour.Popref => 1,
        StackBehaviour.Pop1_pop1 or StackBehaviour.Popi_pop1 or StackBehaviour.Popi_popi or
            StackBehaviour.Popi_popi8 or StackBehaviour.Popi_popr4 or StackBehaviour.Popi_popr8 or
            StackBehaviour.Popref_pop1 or StackBehaviour.Popref_popi => 2,
        StackBehaviour.Popi_popi_popi or StackBehaviour.Popref_popi_popi or StackBehaviour.Popref_popi_popi8 or
            StackBehaviour.Popref_popi_popr4 or StackBehaviour.Popref_popi_popr8 or
            StackBehaviour.Popref_popi_popref => 3,
        _ => throw new InvalidDataException($"Unsupported stack effect: {site}")
    };

    // Whether the body's signature, locals or operands name a memory type.
    static bool Mentions(MethodDefinition method)
    {
        static bool Named(string name) => name.Contains("System.Memory`1", StringComparison.Ordinal) ||
            name.Contains("System.ReadOnlyMemory`1", StringComparison.Ordinal);
        return Named(method.FullName) ||
            method.Body.Variables.Any(variable => Named(variable.VariableType.FullName)) ||
            method.Body.Instructions.Any(site => site.Operand switch
            {
                MemberReference member => Named(member.FullName),
                CallSite signature => Named(signature.FullName),
                _ => false
            });
    }
}
