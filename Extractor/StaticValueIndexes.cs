using System.Runtime.ExceptionServices;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

internal static partial class StaticValues
{
    // One validation reads an unchanged compiled module; specialization creates detached clones.
    internal sealed class Context(ModuleDefinition module)
    {
        readonly Dictionary<(FieldDefinition Field, string Architecture), Value> values = active?.Values ?? [];
        readonly Dictionary<MethodDefinition, ConstructorIndex> constructors = new();
        readonly Dictionary<MethodDefinition, FieldUses> addresses = new();
        readonly Dictionary<MethodDefinition, FieldUses> loads = new();
        readonly Dictionary<MethodDefinition, MethodDefinition?> initializerStatics = new();
        readonly Dictionary<string, MethodSpecialization> specializations = new(StringComparer.Ordinal);
        FieldUses? stores;

        internal MethodDefinition Specialize(MethodReference reference, string architecture)
        {
            if (reference.DeclaringType is not GenericInstanceType) return reference.Resolve();
            if (!specializations.TryGetValue(architecture, out var instances))
                specializations.Add(architecture, instances = new MethodSpecialization(module, architecture));
            return instances.Instantiate(reference);
        }

        readonly Dictionary<ModuleDefinition, Context> references = new();

        internal Value Resolve(FieldReference reference, string architecture = "scalar")
        {
            var field = Field(reference, module, architecture);
            // A referenced field's initializer and stores are read in its own pinned module.
            if (field.Module != module)
            {
                if (!references.TryGetValue(field.Module, out var home))
                    references.Add(field.Module, home = new Context(field.Module));
                return home.Resolve(reference, architecture);
            }
            if (!values.TryGetValue((field, architecture), out var value))
                values.Add((field, architecture), value = Compute(field, module, architecture, this));
            return value;
        }

        internal ConstructorIndex Constructor(MethodDefinition method)
        {
            if (!constructors.TryGetValue(method, out var index))
                constructors.Add(method, index = new ConstructorIndex(method));
            return index;
        }

        internal MethodDefinition? OutsideStore(FieldDefinition field, MethodDefinition constructor)
        {
            stores ??= FieldUses.Scan(module.GetTypes().SelectMany(type => type.Methods)
                .Where(method => method.HasBody), Code.Stsfld);
            return stores.First(field, constructor);
        }

        // Names compares spellings before it resolves, so an unrelated field of an unpinned assembly is never resolved.
        internal MethodDefinition? SlotAddress(FieldDefinition field) =>
            module.GetTypes().SelectMany(type => type.Methods).FirstOrDefault(method => method.HasBody &&
                method.Body.Instructions.Any(site => Names(site, field, Code.Ldsflda)));

        internal MethodDefinition? InitializerStaticAccess(MethodDefinition initializer)
        {
            if (initializerStatics.TryGetValue(initializer, out var first)) return first;
            first = Closure(initializer, module).FirstOrDefault(method => method.Body.Instructions.Any(instruction =>
                instruction.OpCode.Code is Code.Ldsfld or Code.Ldsflda or Code.Stsfld));
            initializerStatics.Add(initializer, first);
            return first;
        }
        internal MethodDefinition? AddressTaken(FieldDefinition field, MethodDefinition constructor)
        {
            if (!addresses.TryGetValue(constructor, out var uses))
                addresses.Add(constructor, uses = FieldUses.Scan(Closure(constructor, module), Code.Ldsflda));
            return uses.First(field);
        }

        // An initializer that loads an array field can write its elements after the recognized store.
        internal MethodDefinition? LoadedDuringInitialization(FieldDefinition field, MethodDefinition constructor)
        {
            if (!loads.TryGetValue(constructor, out var uses))
                loads.Add(constructor, uses = FieldUses.Scan(Closure(constructor, module), Code.Ldsfld));
            return uses.First(field);
        }

        // Direct element stores require caller-supplied contents. An escape or address still rejects the field,
        // even when a prior load already established that the elements can change.
        internal MethodDefinition? UnsupportedArrayUse(FieldDefinition field, MethodDefinition constructor,
            Arrays.Element element, out bool written)
        {
            written = false;
            foreach (var method in module.GetTypes().SelectMany(type => type.Methods).Where(method => method.HasBody))
            {
                var code = method.Body.Instructions;
                for (var index = 0; index < code.Count; index++)
                {
                    if (Names(code[index], field, Code.Ldsflda)) return method;
                    if (method == constructor || !Names(code[index], field, Code.Ldsfld)) continue;
                    if (ArrayConsumer(code, index + 1) is not { } use) return method;
                    if (ReadOnlyConsumer(use.Instruction, use.Above)) continue;
                    if (method.IsConstructor || use.Above != 2 ||
                        StoredWidth(use.Instruction, element) != element.Width)
                        return method;
                    written = true;
                }
            }
            return null;
        }
    }

    static bool Names(Instruction instruction, FieldDefinition field, Code opcode) =>
        instruction.OpCode.Code == opcode && instruction.Operand is FieldReference reference &&
        reference.Name == field.Name && reference.DeclaringType.FullName == field.DeclaringType.FullName &&
        reference.Resolve() == field;

    // Follows a loaded array through straight-line code to the instruction that consumes it.
    static (Instruction Instruction, int Above)? ArrayConsumer(IList<Instruction> code, int start)
    {
        var above = 0;
        for (var index = start; index < code.Count; index++)
        {
            var instruction = code[index];
            if (StackEffect(instruction) is not var (pops, pushes)) return null;
            if (pops > above) return (instruction, above);
            if (instruction.OpCode.FlowControl is not (FlowControl.Next or FlowControl.Call or FlowControl.Meta))
                return null;
            above += pushes - pops;
        }
        return null;
    }

    // The array must fill the consumer's array operand, with `above` values over it: the bottom operand of ldlen
    // and ldelem, and the first parameter of a ReadOnlySpan constructor or conversion. A ReadOnlySpan grants no
    // write in safe code; MemoryMarshal and Unsafe writes, like reflection, stay excluded.
    static bool ReadOnlyConsumer(Instruction instruction, int above) => instruction.OpCode.Code switch
    {
        Code.Ldlen => above == 0,
        Code.Ldelem_I1 or Code.Ldelem_U1 or Code.Ldelem_I2 or Code.Ldelem_U2 or Code.Ldelem_I4 or
            Code.Ldelem_U4 or Code.Ldelem_I8 or Code.Ldelem_I or Code.Ldelem_Any => above == 1,
        Code.Call or Code.Newobj => instruction.Operand is MethodReference method &&
            (instruction.OpCode.Code == Code.Newobj ? method.Name == ".ctor"
                : method.Name == ".ctor" ? method.HasThis : method.Name == "op_Implicit" && !method.HasThis) &&
            method.DeclaringType is GenericInstanceType { ElementType.FullName: "System.ReadOnlySpan`1" } owner &&
            RuntimeModels.ExactScope(owner.ElementType, PlatformAssemblies.SystemRuntime) &&
            method.Parameters.Count > 0 && method.Parameters[0].ParameterType is ArrayType &&
            above == method.Parameters.Count - 1,
        _ => false
    };

    // Values an instruction pops and pushes; null for one whose effect its opcode and operand do not fix.
    static (int Pops, int Pushes)? StackEffect(Instruction instruction)
    {
        var method = instruction.Operand as MethodReference;
        int? pops = instruction.OpCode.StackBehaviourPop switch
        {
            StackBehaviour.Pop0 => 0,
            StackBehaviour.Pop1 or StackBehaviour.Popi or StackBehaviour.Popref => 1,
            StackBehaviour.Pop1_pop1 or StackBehaviour.Popi_pop1 or StackBehaviour.Popi_popi or
                StackBehaviour.Popi_popi8 or StackBehaviour.Popi_popr4 or StackBehaviour.Popi_popr8 or
                StackBehaviour.Popref_pop1 or StackBehaviour.Popref_popi => 2,
            StackBehaviour.Popi_popi_popi or StackBehaviour.Popref_popi_popi or
                StackBehaviour.Popref_popi_popi8 or StackBehaviour.Popref_popi_popr4 or
                StackBehaviour.Popref_popi_popr8 or StackBehaviour.Popref_popi_popref => 3,
            StackBehaviour.Varpop when method is not null && instruction.OpCode.Code is Code.Call or Code.Callvirt =>
                method.Parameters.Count + (method.HasThis && !method.ExplicitThis ? 1 : 0),
            StackBehaviour.Varpop when method is not null && instruction.OpCode.Code == Code.Newobj =>
                method.Parameters.Count,
            _ => null
        };
        int? pushes = instruction.OpCode.StackBehaviourPush switch
        {
            StackBehaviour.Push0 => 0,
            StackBehaviour.Push1 or StackBehaviour.Pushi or StackBehaviour.Pushi8 or
                StackBehaviour.Pushr4 or StackBehaviour.Pushr8 or StackBehaviour.Pushref => 1,
            StackBehaviour.Push1_push1 => 2,
            StackBehaviour.Varpush when method is not null =>
                method.ReturnType.MetadataType == MetadataType.Void ? 0 : 1,
            _ => null
        };
        return pops is { } popped && pushes is { } pushed ? (popped, pushed) : null;
    }

    sealed record Occurrence(MethodDefinition? Method, int Order, ExceptionDispatchInfo? Error = null);

    // Two distinct methods suffice because a query can exclude only its own static constructor.
    sealed class FirstMethods
    {
        internal Occurrence? First;
        internal Occurrence? Second;
        internal void Add(Occurrence occurrence)
        {
            if (First is null) First = occurrence;
            else if (Second is null && First.Method != occurrence.Method) Second = occurrence;
        }
        internal Occurrence? Except(MethodDefinition? excluded) =>
            excluded is not null && First?.Method == excluded ? Second : First;
    }

    sealed class FieldUses
    {
        readonly Dictionary<FieldDefinition, FirstMethods> fields = new();
        readonly FirstMethods errors = new();

        internal static FieldUses Scan(IEnumerable<MethodDefinition> methods, Code opcode)
        {
            var uses = new FieldUses();
            var order = 0;
            try
            {
                foreach (var method in methods)
                    foreach (var instruction in method.Body.Instructions)
                    {
                        order++;
                        try
                        {
                            if (Stored(instruction, opcode) is not { } field) continue;
                            if (!uses.fields.TryGetValue(field, out var occurrences))
                                uses.fields.Add(field, occurrences = new FirstMethods());
                            occurrences.Add(new(method, order));
                        }
                        catch (Exception error)
                        {
                            uses.errors.Add(new(method, order, ExceptionDispatchInfo.Capture(error)));
                        }
                    }
            }
            catch (Exception error)
            {
                uses.errors.Add(new(null, ++order, ExceptionDispatchInfo.Capture(error)));
            }
            return uses;
        }

        internal MethodDefinition? First(FieldDefinition field, MethodDefinition? excluded = null)
        {
            var found = fields.GetValueOrDefault(field)?.Except(excluded);
            var error = errors.Except(excluded);
            if (error is not null && (found is null || error.Order < found.Order)) error.Error!.Throw();
            return found?.Method;
        }
    }

    internal sealed class ConstructorIndex
    {
        readonly Dictionary<FieldDefinition, List<int>> stores = new();
        readonly ExceptionDispatchInfo? storeError;
        readonly Instruction?[] reentries;
        internal int FirstControlTransfer { get; }

        internal ConstructorIndex(MethodDefinition method)
        {
            var code = method.Body.Instructions;
            var positions = new InstructionIndex(method);
            FirstControlTransfer = code.Count;
            reentries = new Instruction?[code.Count];
            for (var index = 0; index < code.Count; index++)
            {
                var instruction = code[index];
                try
                {
                    if (Stored(instruction, Code.Stsfld) is { } field)
                    {
                        if (!stores.TryGetValue(field, out var indices)) stores.Add(field, indices = []);
                        indices.Add(index);
                    }
                }
                catch (Exception error) { storeError ??= ExceptionDispatchInfo.Capture(error); }
                if (FirstControlTransfer == code.Count &&
                    (instruction.OpCode.FlowControl is not (FlowControl.Next or FlowControl.Call or FlowControl.Meta) ||
                        instruction.OpCode.Code == Code.Jmp)) FirstControlTransfer = index;
                var earliest = instruction.Operand switch
                {
                    Instruction target => positions.Position(target),
                    Instruction[] targets when targets.Length != 0 => targets.Min(positions.Position),
                    _ => code.Count
                };
                if (earliest < code.Count)
                {
                    earliest = Math.Max(0, earliest);
                    reentries[earliest] ??= instruction;
                }
            }
            Instruction? first = null;
            for (var index = 0; index < reentries.Length; index++)
            {
                if (reentries[index] is { } candidate &&
                    (first is null || positions.Position(candidate) < positions.Position(first))) first = candidate;
                reentries[index] = first;
            }
        }

        internal IReadOnlyList<int> Stores(FieldDefinition field)
        {
            storeError?.Throw();
            return stores.GetValueOrDefault(field) ?? (IReadOnlyList<int>)Array.Empty<int>();
        }
        internal Instruction? Reentry(int store) => reentries[store];
    }
}
