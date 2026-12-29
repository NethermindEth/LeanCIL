using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

internal enum CallKind { Static, Instance, Tail }

/// <summary>The managed targets of reachable raw sites in one extraction.</summary>
internal sealed class ResolvedCallSites
{
    readonly Dictionary<Instruction, MethodDefinition> direct = [];
    readonly Dictionary<Instruction, VirtualDispatch.Entry[]> virtualSlots = [];
    readonly Dictionary<MethodDefinition, string> instanceLinks = [];
    readonly HashSet<Instruction> modelCalls = [];
    readonly HashSet<Instruction> externalCalls = [];
    readonly Dictionary<Instruction, MethodDefinition> callbacks = [];

    internal void Add(Instruction site, MethodDefinition target)
    {
        if (site.OpCode.Code is Code.Call or Code.Callvirt or Code.Newobj or Code.Ldftn)
            direct.Add(site, target);
    }

    internal void AddVirtual(Instruction site, VirtualDispatch.Entry[] targets) => virtualSlots.Add(site, targets);

    internal void AddModel(Instruction site) => modelCalls.Add(site);

    /// <summary>A <c>String.Create</c> call entering the callback its folded delegate names.</summary>
    internal void AddCallback(Instruction site, MethodDefinition target) => callbacks.Add(site, target);

    internal bool IsModel(Instruction site) => modelCalls.Contains(site);

    /// <summary>A declared external site has no managed target or builtin runtime model.</summary>
    internal void AddExternal(Instruction site) => externalCalls.Add(site);

    internal bool IsExternal(Instruction site) => externalCalls.Contains(site);

    /// <summary>The closed managed target selected for this site and its extraction index.</summary>
    internal (MethodDefinition Method, int Index) Target(Instruction site,
        IReadOnlyDictionary<MethodDefinition, int> indices) =>
        direct.TryGetValue(site, out var target) && indices.TryGetValue(target, out var index)
            ? (target, index) : throw new InvalidDataException($"Unsupported or unresolved call: {site.Operand}");

    /// <summary>The bound direct callee and its stack arity at a call instruction in a proof outline.</summary>
    internal (CallKind Kind, int Method, int Arguments)? OutlineTarget(Instruction site,
        IReadOnlyDictionary<MethodDefinition, int> indices, ImportResolution? imports)
    {
        var code = site.OpCode.Code;
        if (code is not (Code.Call or Code.Callvirt)) return null;
        if (imports?.Slot(site) is int slot)
        {
            var reference = (MethodReference)site.Operand;
            return (code == Code.Callvirt ? CallKind.Instance : CallKind.Static, indices.Count + slot,
                reference.Parameters.Count + (reference.HasThis ? 1 : 0));
        }
        if (!direct.TryGetValue(site, out var callee) || virtualSlots.ContainsKey(site)) return null;
        var kind = TailCalls.IsCall(site) ? CallKind.Tail :
            ObjectTypes.ReceiverCall(site) ? CallKind.Instance : CallKind.Static;
        return (kind, indices[callee], callee.Parameters.Count + (callee.HasThis ? 1 : 0));
    }

    /// <summary>The validated receiver cases of a virtual slot, in dispatch order.</summary>
    internal VirtualDispatch.Entry[]? VirtualTargets(Instruction site) => virtualSlots.GetValueOrDefault(site);

    /// <summary>The admitted target kind for this raw call, address or constructor, including its prefixes.</summary>
    internal bool BindsOperand(Instruction site, ImportResolution? imports)
    {
        var code = site.OpCode.Code;
        if (imports?.Slot(site) is not null)
            return code == Code.Call && site.Previous?.OpCode.Code != Code.Constrained && !TailCalls.IsCall(site) ||
                code == Code.Callvirt && site.Previous?.OpCode.OpCodeType != OpCodeType.Prefix;
        return code switch
        {
            Code.Call or Code.Callvirt when site.Previous?.OpCode.Code == Code.Constrained =>
                direct.ContainsKey(site) || IsModel(site) && GenericMath.TruncatingCall(site),
            Code.Call when TailCalls.IsCall(site) => direct.ContainsKey(site),
            Code.Call => direct.ContainsKey(site) || IsModel(site) || IsExternal(site) || callbacks.ContainsKey(site),
            Code.Newobj => direct.ContainsKey(site) || IsModel(site) || callbacks.ContainsKey(site),
            Code.Callvirt => site.Previous?.OpCode.OpCodeType != OpCodeType.Prefix &&
                (IsExternal(site) || site.Operand is MethodReference pool &&
                    (ArrayPools.CallModel(pool, code) || Lists.CallModel(pool, code)) ||
                    ObjectTypes.ReceiverCall(site) && (direct.ContainsKey(site) || virtualSlots.ContainsKey(site))),
            Code.Ldftn => direct.ContainsKey(site),
            Code.Calli => site.Operand is CallSite,
            _ => true
        };
    }

    /// <summary>Each occupied pc names its managed targets in program order. Model calls have no link.</summary>
    internal List<(int Pc, string Link)> Links(MethodDefinition method, IReadOnlySet<Instruction> reachable,
        IReadOnlyDictionary<MethodDefinition, int> indices, ImportResolution? imports,
        MetadataValidation.LayoutContext layouts, SortedSet<int>? linkedMethods)
    {
        int Callee(int index)
        {
            linkedMethods?.Add(index);
            return index;
        }

        List<(int, string)> entries = [];
        for (var pc = 0; pc < method.Body.Instructions.Count; pc++)
        {
            var site = method.Body.Instructions[pc];
            if (!reachable.Contains(site)) continue;
            if (imports?.Slot(site) is int slot)
                entries.Add((pc, $".direct {Callee(indices.Count + slot)}"));
            else if (site.OpCode.Code == Code.Calli && site.Operand is CallSite signature)
            {
                var catalog = ManagedPointers.Catalog(signature, indices, indices[method],
                    site.Previous?.OpCode.Code == Code.Tail);
                string Name(int index) => LeanText.MethodNumber(Callee(index));
                var table = string.Join(", ", catalog.Select(target => target.Lean(Name)));
                entries.Add((pc, $".indirect [{table}]"));
            }
            else if (callbacks.TryGetValue(site, out var callback))
            {
                var target = ManagedPointers.Target(callback, Callee(indices[callback]));
                entries.Add((pc, $".indirect [{target.Lean(LeanText.MethodNumber)}]"));
            }
            else if (virtualSlots.TryGetValue(site, out var targets))
            {
                var cases = new string[targets.Length];
                for (var position = 0; position < targets.Length; position++)
                {
                    var entry = targets[position];
                    cases[position] = $"({GenericEvidence.ObjectType(entry.Class)}, {Callee(indices[entry.Body])})";
                }
                entries.Add((pc, $".virtual [{string.Join(", ", cases)}]"));
            }
            else if (direct.TryGetValue(site, out var target))
            {
                var index = Callee(indices[target]);
                var link = site.OpCode.Code switch
                {
                    Code.Ldftn => $".address {index}",
                    Code.Newobj when ObjectTypes.Candidate(target.DeclaringType) =>
                        InstanceLink(target, index, layouts),
                    Code.Newobj => ValueLink(MethodSpecialization.DeclaringType(target), index, layouts),
                    _ => $".direct {index}"
                };
                entries.Add((pc, link));
            }
        }
        return entries;
    }

    /// <summary>A holder constructor needs a temporary with its field reserved.</summary>
    static string ValueLink(TypeReference owner, int index, MetadataValidation.LayoutContext layouts)
    {
        var layout = layouts.AggregateLayout(owner);
        return layout.Spans is [var field]
            ? $".holder {index} {layout.Size} {field.ToLean()}"
            : $".aggregate {index} {layout.Size}";
    }

    string InstanceLink(MethodDefinition constructor, int index, MetadataValidation.LayoutContext layouts)
    {
        if (instanceLinks.TryGetValue(constructor, out var link)) return link;
        var allocation = ObjectTypes.AllocationOf(constructor, layouts);
        var structs = string.Join(", ", allocation.Structs.Select(field => $"({field.Index}, {field.Size})"));
        link = $".object {index} {LeanText.ClassList(allocation.Bases)} {allocation.Size} [{structs}]";
        instanceLinks.Add(constructor, link);
        return link;
    }
}
