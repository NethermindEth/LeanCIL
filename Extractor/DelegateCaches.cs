using System.Runtime.CompilerServices;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

/// <summary>
/// Folds the compiler's lazily cached delegate passed straight to <c>String.Create</c> into the address of its target.
/// </summary>
/// <remarks>
/// The window starts <c>ldsfld cache; dup; brtrue call; pop; ldsfld receiver; ldftn target</c>.
/// It ends <c>newobj D::.ctor(object, native int); dup; stsfld cache; call String.Create</c>.
/// This mirrors <c>CIL.Extraction.delegateCacheFold</c>, and Lean rechecks the window.
/// The loads, the test and the store decode to <c>nop</c>, so the call receives the target's address.
/// Whether the cache was filled or not, the delegate it holds names the same target.
/// <see cref="Validate"/> checks that over the whole module, which Lean cannot see.
/// Every access to the cache is such a window with the same target and receiver.
/// The receiver is a static readonly field that only its type's unobservable static constructor fills.
/// The target never reads its receiver, so the receiver's identity is unobservable.
/// </remarks>
internal static class DelegateCaches
{
    /// <summary>One folded window: its first instruction, the cache, the receiver, the target and the call.</summary>
    internal sealed record Fold(Instruction Head, FieldReference Cache, FieldReference Receiver,
        MethodReference Target, Instruction Address, Instruction Call);

    /// <summary>
    /// The folds of a body, keyed by the call each feeds, by the <c>ldftn</c> each keeps and by its cache accesses.
    /// It also holds the instructions that decode to <c>nop</c> and the instructions after each head.
    /// No branch may enter an instruction after a head.
    /// </summary>
    internal sealed record Analysis(Dictionary<Instruction, Fold> Calls, Dictionary<Instruction, Fold> Addresses,
        Dictionary<Instruction, Fold> Caches, HashSet<Instruction> Owned, HashSet<Instruction> Interior);

    const int Length = 10;
    const int AddressOffset = 5;
    static readonly string RuntimeScope = TypeTests.RuntimeScope;

    static readonly ConditionalWeakTable<MethodDefinition, Analysis> cache = new();
    static readonly ConditionalWeakTable<ModuleDefinition, Dictionary<FieldDefinition, List<(MethodDefinition Method,
        Instruction Site)>>> uses = new();

    /// <summary>The folds of <paramref name="method"/>, found as <c>CIL.Extraction.foldRoles</c> finds them.</summary>
    internal static Analysis Analyze(MethodDefinition method) => cache.GetValue(method, Compute);

    static readonly ConditionalWeakTable<Instruction, Fold> owned = new();

    /// <summary>Whether an analyzed body folds <paramref name="site"/> into <c>nop</c>.</summary>
    /// <remarks>Its method was analyzed when its reachable instructions were found.</remarks>
    internal static bool Folded(Instruction site) => owned.TryGetValue(site, out _);

    static Analysis Compute(MethodDefinition method)
    {
        var analysis = new Analysis([], [], [], [], []);
        if (!method.HasBody)
        {
            return analysis;
        }
        var code = method.Body.Instructions;
        var targets = BranchTargets(code);
        if (method.Body.HasExceptionHandlers)
        {
            foreach (var clause in method.Body.ExceptionHandlers)
            {
                targets.Add(clause.HandlerStart);
                if (clause.FilterStart is { } filter)
                {
                    targets.Add(filter);
                }
            }
        }
        for (var at = 0; at + Length <= code.Count; at++)
        {
            if (Window(code, at) is not { } fold)
            {
                continue;
            }
            // A branch into the window leaves the fold unrecognized, as Lean blocks it.
            if (Enumerable.Range(at + 1, Length - 2).Any(index => targets.Contains(code[index])))
            {
                continue;
            }
            analysis.Calls.Add(fold.Call, fold);
            analysis.Addresses.Add(fold.Address, fold);
            analysis.Caches.Add(code[at], fold);
            analysis.Caches.Add(code[at + Length - 2], fold);
            for (var index = at; index < at + Length - 1; index++)
            {
                if (index != at + AddressOffset)
                {
                    analysis.Owned.Add(code[index]);
                    owned.AddOrUpdate(code[index], fold);
                }
                if (index != at)
                {
                    analysis.Interior.Add(code[index]);
                }
            }
            at += Length - 2;
        }
        return analysis;
    }

    static HashSet<Instruction> BranchTargets(IList<Instruction> code)
    {
        HashSet<Instruction> targets = [];
        foreach (var instruction in code)
        {
            if (instruction.Operand is Instruction target)
            {
                targets.Add(target);
            }
            else if (instruction.Operand is Instruction[] cases)
            {
                targets.UnionWith(cases);
            }
        }
        return targets;
    }

    static Fold? Window(IList<Instruction> code, int at)
    {
        if (code[at] is not { OpCode.Code: Code.Ldsfld, Operand: FieldReference cached } ||
            code[at + 1].OpCode.Code != Code.Dup ||
            code[at + 2] is not { OpCode.Code: Code.Brtrue or Code.Brtrue_S, Operand: Instruction join } ||
            code[at + 3].OpCode.Code != Code.Pop ||
            code[at + 4] is not { OpCode.Code: Code.Ldsfld, Operand: FieldReference receiver } ||
            code[at + 5] is not { OpCode.Code: Code.Ldftn, Operand: MethodReference target } ||
            code[at + 6] is not { OpCode.Code: Code.Newobj, Operand: MethodReference constructor } ||
            code[at + 7].OpCode.Code != Code.Dup ||
            code[at + 8] is not { OpCode.Code: Code.Stsfld, Operand: FieldReference stored } ||
            code[at + 9] is not { OpCode.Code: Code.Call, Operand: MethodReference consumer } ||
            join != code[at + 9])
        {
            return null;
        }
        // The same FieldDef can denote different caches on two instantiations of the lambda class.
        var owner = receiver.DeclaringType;
        if (!SameType(cached.DeclaringType, owner) || !SameType(stored.DeclaringType, owner) ||
            !SameType(target.DeclaringType, owner) || target is GenericInstanceMethod || target.HasGenericParameters)
        {
            return null;
        }
        var definition = receiver.Resolve()?.DeclaringType;
        var field = cached.Resolve();
        if (definition is null || field is null || field.DeclaringType != definition || stored.Resolve() != field ||
            !target.HasThis || Definition(target)?.DeclaringType != definition ||
            StringCreateState(consumer) is not { } state)
        {
            return null;
        }
        var instance = owner as GenericInstanceType;
        if (GenericStructs.Substitute(field.FieldType, instance) is not GenericInstanceType
            {
                ElementType.FullName: "System.Buffers.SpanAction`2", GenericArguments: [var character, var argument]
            } action || character.MetadataType != MetadataType.Char ||
            LayoutEvidence.Scope(action.ElementType) != RuntimeScope || !SameType(argument, state) ||
            !DelegateConstructor(constructor, action))
        {
            return null;
        }
        return new Fold(code[at], cached, receiver, target, code[at + AddressOffset], code[at + 9]);
    }

    // `D::.ctor(object, native int)` of the cache's delegate type, as CIL.Extraction.delegateConstructor states it.
    static bool DelegateConstructor(MethodReference constructor, TypeReference delegateType) =>
        constructor is { Name: ".ctor", HasThis: true, ExplicitThis: false, Parameters.Count: 2 } &&
        constructor is not GenericInstanceMethod && constructor.ReturnType.MetadataType == MetadataType.Void &&
        SameType(constructor.DeclaringType, delegateType) &&
        constructor.Parameters[0].ParameterType.MetadataType == MetadataType.Object &&
        constructor.Parameters[1].ParameterType.MetadataType == MetadataType.IntPtr;

    /// <summary>
    /// The state type of System.Runtime's <c>String.Create&lt;TState&gt;</c>.
    /// Its parameters are <c>(int, TState, SpanAction&lt;char, TState&gt;)</c>; any other method gives null.
    /// </summary>
    internal static TypeReference? StringCreateState(MethodReference method)
    {
        if (method is not GenericInstanceMethod { GenericArguments.Count: 1 } instance ||
            instance.ElementMethod is not { Name: "Create", HasThis: false, Parameters.Count: 3 } element ||
            element.DeclaringType.FullName != "System.String" ||
            LayoutEvidence.Scope(element.DeclaringType) != RuntimeScope ||
            element.ReturnType.MetadataType != MetadataType.String ||
            element.Parameters[0].ParameterType.MetadataType != MetadataType.Int32 ||
            !MethodParameterZero(element.Parameters[1].ParameterType) ||
            element.Parameters[2].ParameterType is not GenericInstanceType
            {
                ElementType.FullName: "System.Buffers.SpanAction`2", GenericArguments: [var character, var state]
            } action ||
            !MethodParameterZero(state) || character.MetadataType != MetadataType.Char ||
            LayoutEvidence.Scope(action.ElementType) != RuntimeScope)
        {
            return null;
        }
        return instance.GenericArguments[0];
    }

    static bool MethodParameterZero(TypeReference type) =>
        type is GenericParameter { Type: GenericParameterType.Method, Position: 0 };

    static bool SameType(TypeReference left, TypeReference right) =>
        StructuralSignatures.Current.Type(left) == StructuralSignatures.Current.Type(right);

    /// <summary>
    /// Checks the facts the fold relies on across the module of <paramref name="method"/>.
    /// Every access to the cache is the load or store of such a window with the same target and receiver.
    /// The receiver is a static readonly field written only by its type's unobservable static constructor.
    /// The target is a non-virtual instance method of that type that never reads its receiver.
    /// </summary>
    internal static void Validate(MethodDefinition method, Fold fold)
    {
        var module = method.Module;
        var cacheField = fold.Cache.Resolve() ?? throw Refusal(fold, "the cache field resolves");
        var receiverField = fold.Receiver.Resolve() ?? throw Refusal(fold, "the receiver field resolves");
        var target = Definition(fold.Target) ?? throw Refusal(fold, "the target resolves");
        var owner = receiverField.DeclaringType;
        if (!OwnsCaches(owner))
        {
            throw Refusal(fold, "a private compiler-generated class owns the cache");
        }
        // Cecil matches a field's type by full name whatever its assembly, so `Uses` could miss a write to a namesake.
        if (owner.Fields.Count(field => field.Name == cacheField.Name) != 1 ||
            owner.Fields.Count(field => field.Name == receiverField.Name) != 1)
        {
            throw Refusal(fold, "the cache and the receiver each have a unique field name on their owner");
        }
        if (StaticValues.ThreadStatic(cacheField) || StaticValues.ThreadStatic(receiverField) ||
            StaticValues.UnsafeAccessor(module) is not null)
        {
            throw Refusal(fold, "both fields are shared and the module declares no UnsafeAccessor");
        }
        if (cacheField.Module != module || cacheField.DeclaringType != owner || !cacheField.IsStatic ||
            cacheField.IsInitOnly || cacheField.HasConstant || cacheField.HasFieldRVA)
        {
            throw Refusal(fold, "the cache is a mutable static field of the receiver's type");
        }
        if (!receiverField.IsStatic || !receiverField.IsInitOnly || receiverField.HasConstant ||
            receiverField.HasFieldRVA || !StaticInitializers.Unobservable(owner) || !Initialized(owner, receiverField))
        {
            throw Refusal(fold, "the receiver is a static readonly field its type's static constructor fills");
        }
        if (target.DeclaringType != owner || target.IsStatic || target.IsVirtual || !target.HasBody ||
            !ReceiverUnused(target))
        {
            throw Refusal(fold, "the target is a non-virtual instance method that never reads its receiver");
        }
        var accesses = Uses(module);
        foreach (var (body, site) in accesses.GetValueOrDefault(receiverField, []))
        {
            var initializer = body.IsConstructor && body.IsStatic && body.DeclaringType == owner;
            if (site.OpCode.Code != Code.Ldsfld && !initializer)
            {
                throw Refusal(fold,
                    $"no code but its static constructor writes or addresses the receiver, as {site} does");
            }
        }
        foreach (var (body, site) in accesses.GetValueOrDefault(cacheField, []))
        {
            if (!Analyze(body).Caches.TryGetValue(site, out var other) || Definition(other.Target) != target ||
                other.Receiver.Resolve() != receiverField)
            {
                throw Refusal(fold, $"every access to the cache is such a window with the same target, unlike {site}");
            }
        }
    }

    // Whether `type` is a private class the compiler generated, the only owner of an admitted cache and receiver.
    static bool OwnsCaches(TypeDefinition type) =>
        type.IsNestedPrivate && type.CustomAttributes.Any(attribute =>
            attribute.AttributeType.FullName == "System.Runtime.CompilerServices.CompilerGeneratedAttribute");

    // The definition a target names, before any specialization of its owner.
    static MethodDefinition? Definition(MethodReference target) =>
        target.Resolve() is { } resolved ? MethodSpecialization.Definition(resolved) : null;

    // The static constructor stores a fresh instance into the receiver.
    // `StaticInitializers.Unobservable` checked that it does nothing else.
    static bool Initialized(TypeDefinition owner, FieldDefinition receiver) =>
        owner.Methods.Single(method => method.IsConstructor && method.IsStatic).Body.Instructions
            .Any(instruction => instruction is { OpCode.Code: Code.Stsfld, Operand: FieldReference stored } &&
                stored.Resolve() == receiver);

    /// <summary>Whether no instruction of <paramref name="method"/> loads, addresses or stores argument 0.</summary>
    /// <remarks>Lean checks the same with <c>CIL.Extraction.receiverUnused</c>.</remarks>
    internal static bool ReceiverUnused(MethodDefinition method) => method.Body.Instructions.All(instruction =>
        instruction.OpCode.Code switch
        {
            Code.Ldarg_0 => false,
            Code.Ldarg or Code.Ldarg_S or Code.Ldarga or Code.Ldarga_S or Code.Starg or Code.Starg_S =>
                MethodArguments.Index(method, (ParameterDefinition)instruction.Operand) != 0,
            _ => true
        });

    // Every access in the module of a static field that `Validate` can admit, with the method holding it, by its field.
    // Resolving any other field could need an unpinned assembly.
    // A reference is matched by name whatever its scope, since another assembly can forward it to this module.
    static Dictionary<FieldDefinition, List<(MethodDefinition Method, Instruction Site)>> Uses(
        ModuleDefinition module) =>
        uses.GetValue(module, static module =>
        {
            Dictionary<FieldDefinition, List<(MethodDefinition, Instruction)>> accesses = [];
            var candidates = module.GetTypes().Where(OwnsCaches).SelectMany(type => type.Fields)
                .Where(field => field.IsStatic).Select(field => (field.DeclaringType.FullName, field.Name)).ToHashSet();
            foreach (var method in module.GetTypes().SelectMany(type => type.Methods).Where(method => method.HasBody))
            {
                foreach (var instruction in method.Body.Instructions)
                {
                    if (instruction.Operand is FieldReference reference &&
                        candidates.Contains((reference.DeclaringType.GetElementType().FullName, reference.Name)) &&
                        reference.Resolve() is { IsStatic: true } field)
                    {
                        if (!accesses.TryGetValue(field, out var sites))
                        {
                            accesses.Add(field, sites = []);
                        }
                        sites.Add((method, instruction));
                    }
                }
            }
            return accesses;
        });

    static InvalidDataException Refusal(Fold fold, string reason) => new($"""
        Unsupported delegate cache: {fold.Cache.FullName}
          The cached delegate passed to String.Create folds into its target's address only when {reason}.
        """.ReplaceLineEndings("\n"));
}
