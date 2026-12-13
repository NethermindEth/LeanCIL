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
    static readonly string[] memoryHeads = ["Memory`1", "ReadOnlyMemory`1"];
    static readonly string[] viewHeads = [.. memoryHeads, "Span`1", "ReadOnlySpan`1"];

    /// <summary>
    /// Follows every path through a body that names a memory type and requires each value a memory or span slot,
    /// parameter, receiver or return receives to have that exact type when either side is a memory.
    /// </summary>
    /// <remarks>
    /// Each stack entry is the scoped identity of its span or memory type, or null for any other value. Paths that
    /// join with different entries are refused, as no valid body does that.
    /// </remarks>
    internal static void Validate(MethodDefinition method)
    {
        if (!method.HasBody || method.Body.Instructions.Count == 0 || !Mentions(method)) return;
        var states = new Dictionary<Instruction, List<View?>>();
        var pending = new Stack<Instruction>();

        void Enter(Instruction target, List<View?> stack)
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
            var stack = new List<View?>(states[site]);
            foreach (var (target, successor) in Step(method, site, stack)) Enter(target, successor);
        }
    }

    // The successors of one instruction with the stack each receives.
    static IEnumerable<(Instruction, List<View?>)> Step(MethodDefinition method, Instruction site,
        List<View?> stack)
    {
        View? Pop()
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
                var pops = StackEffects.FixedPops(site.OpCode) ??
                    throw new InvalidDataException($"Unsupported stack effect: {site}");
                for (; pops > 0; pops--) Pop();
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
    static void Agree(Instruction site, View? expected, View? actual)
    {
        if (expected is not { } wanted || actual is not { } found) return;
        if (wanted.Identity != found.Identity && (wanted.Memory || found.Memory))
            throw new InvalidDataException($"Unsupported exchange of a memory and a span: {site}\n" +
                $"  expected {wanted.Name}, found {found.Name}");
    }

    /// <summary>A span or memory value, or an address of one, keyed by the scoped identity of its type.</summary>
    readonly record struct View(string Identity, string Name, bool Memory, bool Address);

    // The runtime span or memory type of a value or of an address of one, with modifiers removed.
    static View? Tag(TypeReference type) => Unmodified(type) switch
    {
        ByReferenceType byReference => Address(byReference.ElementType),
        GenericInstanceType { GenericArguments.Count: 1 } view when RuntimeHead(view.ElementType, viewHeads) =>
            new View(Scoped(view), view.FullName, RuntimeHead(view.ElementType, memoryHeads), false),
        _ => null
    };

    static View? Address(TypeReference type) =>
        Tag(type) is { Address: false } view ? view with { Address = true } : null;

    // A span or memory head of System.Runtime, decided by its typed scope rather than its spelling alone.
    static bool RuntimeHead(TypeReference head, string[] names) =>
        head.DeclaringType is null && head.Namespace == "System" && names.Contains(head.Name) &&
        RuntimeModels.ExactScope(head, PlatformAssemblies.SystemRuntime);

    // The type with the assembly of each named component, so a same-spelled type of another scope differs.
    static string Scoped(TypeReference type) => Unmodified(type) switch
    {
        GenericInstanceType generic => Scoped(generic.ElementType) + "<" +
            string.Join(",", generic.GenericArguments.Select(Scoped)) + ">",
        TypeSpecification specification => Scoped(specification.ElementType) + "/" + specification.MetadataType,
        GenericParameter parameter => $"{parameter.Type}:{parameter.Position}",
        var named => LayoutEvidence.Scope(named) + "::" + named.FullName
    };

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

    // Whether the body's signature, locals or operands contain a memory head of any scope; over-approximating here
    // only runs the pass on more bodies.
    static bool Mentions(MethodDefinition method)
    {
        static bool Contains(TypeReference? type) => type switch
        {
            null => false,
            GenericInstanceType generic => Contains(generic.ElementType) || generic.GenericArguments.Any(Contains),
            TypeSpecification specification => Contains(specification.ElementType),
            _ => type.Namespace == "System" && memoryHeads.Contains(type.Name)
        };
        static bool Signature(IMethodSignature signature) =>
            Contains(signature.ReturnType) || signature.Parameters.Any(parameter => Contains(parameter.ParameterType));
        static bool Member(MemberReference member) => member switch
        {
            GenericInstanceMethod generic => Member(generic.ElementMethod) || generic.GenericArguments.Any(Contains),
            MethodReference callee => Contains(callee.DeclaringType) || Signature(callee),
            FieldReference field => Contains(field.DeclaringType) || Contains(field.FieldType),
            TypeReference type => Contains(type),
            _ => false
        };
        return Contains(method.DeclaringType) || Signature(method) ||
            method.Body.Variables.Any(variable => Contains(variable.VariableType)) ||
            method.Body.Instructions.Any(site => site.Operand switch
            {
                MemberReference member => Member(member),
                CallSite signature => Signature(signature),
                _ => false
            });
    }
}
