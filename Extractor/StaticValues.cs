using System.Globalization;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// Readonly fields have one unconditional store, from a literal, M(constants) or new T(constants).
// Lean rechecks stored bytes; recognizing the constructor store remains trusted.
// A scalar whose stored value cannot be computed is opaque: proofs read it from the caller's memory.
// A primitive array field stores a new array, zeroed or filled from constants; Lean reruns the fill.
internal static partial class StaticValues
{
    // Opaque values carry zero bytes that give only the width; no initializer is extracted.
    // An array value names its element's Lean term, carries every element's bytes and the Lean term of the
    // initializer that Lean reruns to rebuild them.
    internal sealed record Value(FieldDefinition Field, MethodDefinition? Initializer, string[] Arguments,
        byte[] Bytes, string? Literal = null, bool Construct = false, bool Opaque = false,
        string? ArrayElement = null, string? ArrayInitializer = null);

    // BitConverter.IsLittleEndian is a profile constant and String.Empty the interned empty literal.
    // Neither is a module static value, and neither is a delegate cache load that decodes to nop.
    internal static bool IsLoad(Instruction instruction) => instruction.OpCode.Code == Code.Ldsfld &&
        !DelegateCaches.Folded(instruction) &&
        !FeatureProfile.PlatformFieldQuery((FieldReference)instruction.Operand) &&
        !StringModels.EmptyFieldQuery((FieldReference)instruction.Operand) ||
        instruction.OpCode.Code == Code.Ldsflda && instruction.Operand is FieldReference reference &&
        reference.Resolve() is { } field && (field.Attributes & FieldAttributes.HasFieldRVA) == 0;

    /// <summary>Whether a scalar field's loads sign-extend, or null for an aggregate or reference field.</summary>
    internal static bool? ScalarSign(FieldDefinition field) =>
        ArrayElementOf(field) is not null || ObjectTypes.GenericCandidate(field.FieldType) ||
            MetadataValidation.IsAggregate(field.FieldType, field.Module) ? null :
            EnumTypes.Storage(field.FieldType).FullName is "System.SByte" or "System.Int16";

    static int Width(FieldDefinition field, string architecture) =>
        ArrayElementOf(field) is { } element ? element.Width :
        MetadataValidation.IsAggregate(field.FieldType, field.Module)
            ? MetadataValidation.Layout(field.FieldType, field.Module, architecture)
            : MetadataValidation.PrimitiveWidth(field.FieldType);

    /// <summary>The element of a field typed as a one-dimensional array of an integer, Boolean or Char.</summary>
    internal static Arrays.Element? ArrayElementOf(FieldDefinition field) =>
        field.FieldType is ArrayType { IsVector: true } array ? Arrays.Primitive(array.ElementType) : null;

    internal static bool ThreadStatic(FieldDefinition field) =>
        field.CustomAttributes.Any(attribute => attribute.AttributeType.FullName == "System.ThreadStaticAttribute");

    static string LeanWord(Word word) => word.Width == 8
        ? $".i64 {word.Bits.ToString(CultureInfo.InvariantCulture)}"
        : $".i32 {word.Bits.ToString(CultureInfo.InvariantCulture)}";

    static byte[] Bytes(Slot? value, FieldDefinition field, string architecture)
    {
        var width = Width(field, architecture);
        if (MetadataValidation.IsAggregate(field.FieldType, field.Module))
        {
            if (value is Snapshot snapshot && snapshot.Data.Length == width) return snapshot.Data;
        }
        else if (value is Word word && word.Width == (width == 8 ? 8 : 4))
            return Enumerable.Range(0, width).Select(index => (byte)(word.Bits >> (8 * index))).ToArray();
        throw Unsupported(field, "Its initializer does not return a complete value of the field's storage type.");
    }

    abstract record Slot;
    sealed record Word(int Width, ulong Bits) : Slot;
    sealed record Snapshot(byte[] Data) : Slot;
    sealed record Self(byte[] Data) : Slot;

    // Evaluating an initializer follows call operands, which validation replaces and a batch restores, so a value
    // must not outlive the extraction that computed it.
    [ThreadStatic] static Scope? active;

    sealed class Scope : IDisposable
    {
        readonly Scope? previous = active;
        internal readonly Dictionary<(FieldDefinition Field, string Architecture), Value> Values = [];

        internal Scope() => active = this;

        public void Dispose() => active = previous;
    }

    /// <summary>
    /// Shares each computed value until the scope is disposed, so that emission names the initializers validation
    /// entered. Outside a scope a <see cref="Context"/> shares values only with itself.
    /// </summary>
    internal static IDisposable BeginScope() => new Scope();

    static InvalidDataException Unsupported(FieldReference field, string reason) =>
        new($"Unsupported static initializer: {field.FullName}\n  {reason}");

    static FieldDefinition? Stored(Instruction i, Code code) =>
        i.OpCode.Code == code && i.Operand is FieldReference f ? f.Resolve() : null;

    static bool Constant(Instruction i) => i.OpCode.Code is Code.Ldc_I4 or Code.Ldc_I4_S or Code.Ldc_I4_M1 or Code.Ldc_I8 ||
        i.OpCode.Code is >= Code.Ldc_I4_0 and <= Code.Ldc_I4_8;

    static bool Conversion(Instruction i) => i.OpCode.Code is Code.Conv_I8 or Code.Conv_U8 or Code.Conv_I4 or Code.Conv_U4 or Code.Conv_I or Code.Conv_U;

    // The loaded field itself; its declaring type's initialization is checked by the caller.
    internal static FieldDefinition Field(FieldReference reference, ModuleDefinition module, string architecture = "scalar")
    {
        FieldDefinition? field = reference.Resolve();
        if (field is not null && ThreadStatic(field))
            throw new InvalidDataException($"Unsupported static field load: {reference.FullName}\n  A [ThreadStatic] " +
                "field holds a per-thread value that its static constructor does not initialize.");
        ModuleDefinition? home = reference.DeclaringType.Scope == module ? module :
            PinnedAssemblies.Active?.ModuleOf(reference.DeclaringType);
        if (field is null || home is null || reference.DeclaringType is TypeSpecification ||
            field.Module != home || reference.FullName != field.FullName || !field.IsStatic || !field.IsInitOnly ||
            (field.Attributes & FieldAttributes.HasFieldRVA) != 0 ||
            field.DeclaringType.HasGenericParameters)
        {
            throw new InvalidDataException($"Unsupported static field load: {reference.FullName}\n  Only static " +
                "readonly integer, enum or reference-free struct fields of pinned assemblies and primitive " +
                "array or singleton fields of the selected assembly are loaded.");
        }
        if (ObjectTypes.GenericCandidate(field.FieldType))
        {
            ValidateSingleton(field, reference, architecture);
            return field;
        }
        if (ArrayElementOf(field) is null)
        {
            RuntimeModels.ValidateTypeIdentity(field.FieldType, home, architecture);
        }
        _ = Width(field, architecture);
        return field;
    }

    /// <summary>Each loaded field's name, qualified by its pin when a reference declares it.</summary>
    internal static SortedSet<string> DisplayNames(IEnumerable<Value> values, ModuleDefinition selected) =>
        new(values.Select(value => InitializationNames.Qualified(
            value.Field.FullName, value.Field.Module, selected)), StringComparer.Ordinal);

    internal static Value Resolve(FieldReference reference, ModuleDefinition module, string architecture = "scalar") =>
        new Context(module).Resolve(reference, architecture);
    static Value Compute(FieldDefinition field, ModuleDefinition module, string architecture, Context context)
    {
        var constructor = field.DeclaringType.Methods.SingleOrDefault(m => m.IsConstructor && m.IsStatic && m.HasBody) ??
            throw Unsupported(field, "No static constructor stores its value.");
        if (constructor.Body.ExceptionHandlers.Count != 0)
            throw Unsupported(field, "The static constructor has exception handlers.");
        var code = constructor.Body.Instructions;
        var constructorIndex = context.Constructor(constructor);
        var stores = constructorIndex.Stores(field);
        if (stores.Count != 1)
            throw Unsupported(field, $"The static constructor stores it {stores.Count} times; exactly one store is admitted.");
        var store = stores[0];
        if (constructorIndex.FirstControlTransfer < store)
            throw Unsupported(field, "Control flow precedes its store, so the store is not unconditional.");
        if (constructorIndex.Reentry(store) is { } branch)
            throw Unsupported(field, $"A branch re-enters the code before its store: {branch}");
        if (context.OutsideStore(field, constructor) is { } writer)
            throw Unsupported(field, $"It is also stored outside its static constructor, in {writer.FullName}.");
        if (context.AddressTaken(field, constructor) is { } addressMethod)
            throw Unsupported(field, $"Its address is taken during initialization, in {addressMethod.FullName}.");
        if (ArrayElementOf(field) is { } element)
            return ComputedArray(field, element, context, constructor, code, store);
        if (ObjectTypes.GenericCandidate(field.FieldType))
        {
            return Singleton(field, context, code, store);
        }
        try
        {
            return Computed(field, module, architecture, context, constructorIndex, code, store);
        }
        // The single constructor store fixes the value even when extraction cannot compute it.
        catch (InvalidDataException) when (!MetadataValidation.IsAggregate(field.FieldType, module))
        {
            return new(field, null, [], new byte[Width(field, architecture)], Opaque: true);
        }
    }

    // The value the constructor stores, or a rejection when it is not a recognized computable shape.
    static Value Computed(FieldDefinition field, ModuleDefinition module, string architecture, Context context,
        ConstructorIndex constructorIndex, IList<Instruction> code, int store)
    {
        if (store > 0 && Stored(code[store - 1], Code.Ldsfld) is { } source && source != field)
        {
            if (source.DeclaringType != field.DeclaringType || source.FieldType.FullName != field.FieldType.FullName ||
                !constructorIndex.Stores(source).Any(index => index < store - 1))
                throw Unsupported(field, $"It copies {source.FullName}, which is not stored earlier in the same static constructor.");
            return context.Resolve(source, architecture) with { Field = field };
        }
        if (store > 0 && !MetadataValidation.IsAggregate(field.FieldType, module) &&
            (Constant(code[store - 1]) || Conversion(code[store - 1])))
        {
            var first = store - 1;
            while (first > 0 && Conversion(code[first])) first--;
            if (!Constant(code[first])) throw Unsupported(field, "Its literal initializer is not an integer constant.");
            var literalStack = new Stack<Slot>();
            for (var index = first; index < store; index++) Step(code[index], literalStack, field);
            if (literalStack.Count != 1 || literalStack.Pop() is not Word literal)
                throw Unsupported(field, "Its literal initializer has an invalid stack.");
            return new(field, null, [], Bytes(literal, field, architecture), LeanWord(literal));
        }
        var construct = store > 0 && code[store - 1].OpCode.Code == Code.Newobj;
        var initializer = store > 0 && code[store - 1].Operand is MethodReference reference &&
            (reference is MethodDefinition || reference.DeclaringType is GenericInstanceType) &&
            reference.Resolve() is { } definition && definition.Module == module
            ? context.Specialize(reference, architecture)
            : null;
        if (store == 0 || code[store - 1].OpCode.Code is not (Code.Call or Code.Newobj) ||
            initializer is null ||
            initializer.Module != module || initializer.HasGenericParameters ||
            (construct ? !initializer.IsConstructor || !initializer.HasThis ||
                initializer.ReturnType.FullName != "System.Void" ||
                MethodSpecialization.DeclaringType(initializer).FullName != field.FieldType.FullName ||
                !MetadataValidation.IsAggregate(field.FieldType, module)
                : !initializer.IsStatic || initializer.ReturnType.FullName != field.FieldType.FullName) ||
            initializer.Parameters.Any(p => p.ParameterType.FullName is not
                ("System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")))
            throw Unsupported(field, "Its value is not a same-assembly static call or struct construction " +
                "with integer constant arguments, or a copy of such a field.");
        var start = store - 1;
        for (var pushed = 0; pushed < initializer.Parameters.Count; )
        {
            if (--start < 0 || !(Constant(code[start]) || Conversion(code[start])))
                throw Unsupported(field, $"The arguments of {initializer.FullName} are not integer constants.");
            if (Constant(code[start])) pushed++;
        }
        var stack = new Stack<Slot>();
        for (var i = start; i < store - 1; i++) Step(code[i], stack, field);
        var arguments = stack.Reverse().ToArray();
        for (var p = 0; p < arguments.Length; p++)
            if (((Word)arguments[p]).Width != MetadataValidation.PrimitiveWidth(initializer.Parameters[p].ParameterType))
                throw Unsupported(field, $"Argument {p} of {initializer.FullName} has the wrong width.");
        if (context.InitializerStaticAccess(initializer) is { } staticAccess)
            throw Unsupported(field, $"Its initializer accesses static fields, in {staticAccess.FullName}.");
        var result = construct ? Construct(initializer, arguments, field, module, 0, architecture, context)
            : Run(initializer, arguments, field, module, 0, architecture, context);
        var bytes = Bytes(result, field, architecture);
        return new Value(field, initializer, arguments.Select(a => LeanWord((Word)a)).ToArray(), bytes,
            Construct: construct);
    }

    static Snapshot Construct(MethodDefinition constructor, Slot[] arguments, FieldDefinition field,
        ModuleDefinition module, int depth, string architecture, Context context)
    {
        byte[] data = new byte[MetadataValidation.Layout(
            MethodSpecialization.DeclaringType(constructor), module, architecture)];
        Run(constructor, [new Self(data), .. arguments], field, module, depth + 1, architecture, context);
        return new Snapshot(data);
    }

    // Same-assembly methods reachable by direct calls; unmodelled code beyond them is a documented assumption.
    static IEnumerable<MethodDefinition> Closure(MethodDefinition root, ModuleDefinition module)
    {
        var seen = new HashSet<MethodDefinition>();
        var pending = new Stack<MethodDefinition>([root]);
        while (pending.TryPop(out var method))
        {
            if (!seen.Add(method) || !method.HasBody) continue;
            yield return method;
            foreach (var i in method.Body.Instructions)
                if (i.Operand is MethodReference callee && callee.Resolve() is { } resolved && resolved.Module == module)
                    pending.Push(resolved);
        }
    }

    // Computes the bytes to emit; an evaluator mistake only makes the Lean certificate fail.
    static Slot? Run(MethodDefinition method, Slot[] arguments, FieldDefinition field, ModuleDefinition module,
        int depth, string architecture, Context context)
    {
        if (depth > 32 || !method.HasBody || method.Body.ExceptionHandlers.Count != 0)
            throw Unsupported(field, $"Its initializer cannot be evaluated: {method.FullName}");
        var stack = new Stack<Slot>();
        foreach (var i in method.Body.Instructions)
        {
            switch (i.OpCode.Code)
            {
                case Code.Ret:
                    return method.ReturnType.FullName == "System.Void" ? null : stack.Pop();
                case Code.Newobj when i.Operand is MethodReference reference && reference.Resolve() is { IsConstructor: true, HasThis: true } constructor &&
                    constructor.Module == module && MetadataValidation.IsAggregate(reference.DeclaringType, module):
                {
                    if (reference.DeclaringType is GenericInstanceType)
                        constructor = context.Specialize(reference, architecture);
                    stack.Push(Construct(constructor, Pop(stack, constructor.Parameters.Count), field, module,
                        depth, architecture, context));
                    break;
                }
                case Code.Call when i.Operand is MethodReference reference && reference is not GenericInstanceMethod &&
                    reference.Resolve() is { IsStatic: true } callee && callee.Module == module:
                    if (reference.DeclaringType is GenericInstanceType)
                        callee = context.Specialize(reference, architecture);
                    if (Run(callee, Pop(stack, callee.Parameters.Count), field, module, depth + 1,
                        architecture, context) is { } result) stack.Push(result);
                    break;
                case Code.Stfld when i.Operand is FieldReference target && target.Resolve() is { IsStatic: false } resolved:
                {
                    var value = stack.Pop();
                    if (stack.Pop() is not Self self) throw Unsupported(field, $"Its initializer stores outside the constructed value: {i}");
                    var fieldType = target.DeclaringType is GenericInstanceType owner
                        ? GenericStructs.Substitute(resolved.FieldType, owner) : resolved.FieldType;
                    int offset = MetadataValidation.FieldOffset(target.DeclaringType, resolved, module, architecture);
                    int width = MetadataValidation.FieldSize(fieldType, module, architecture);
                    for (var b = 0; b < width; b++)
                        self.Data[offset + b] = value switch
                        {
                            Word word => (byte)(b < 8 ? word.Bits >> (8 * b) : 0),
                            Snapshot snapshot when snapshot.Data.Length == width => snapshot.Data[b],
                            _ => throw Unsupported(field, $"Its initializer stores an unsupported value: {i}")
                        };
                    break;
                }
                case Code.Ldarg_0 or Code.Ldarg_1 or Code.Ldarg_2 or Code.Ldarg_3:
                    stack.Push(arguments[i.OpCode.Code - Code.Ldarg_0]);
                    break;
                case Code.Ldarg or Code.Ldarg_S:
                    stack.Push(arguments[MethodArguments.Index(method, (ParameterDefinition)i.Operand)]);
                    break;
                default:
                    Step(i, stack, field);
                    break;
            }
        }
        throw Unsupported(field, $"Its initializer does not return: {method.FullName}");
    }

    static Slot[] Pop(Stack<Slot> stack, int count)
    {
        var values = new Slot[count];
        for (var k = count - 1; k >= 0; k--) values[k] = stack.Pop();
        return values;
    }

    static void Step(Instruction i, Stack<Slot> stack, FieldDefinition field)
    {
        ulong Top() => stack.Pop() is Word word ? word.Width == 4 ? word.Bits & 0xffffffff : word.Bits
            : throw Unsupported(field, $"Its initializer converts a non-integer value: {i}");
        switch (i.OpCode.Code)
        {
            case Code.Nop: break;
            case Code.Ldc_I4_M1: stack.Push(new Word(4, 0xffffffff)); break;
            case >= Code.Ldc_I4_0 and <= Code.Ldc_I4_8: stack.Push(new Word(4, (ulong)(i.OpCode.Code - Code.Ldc_I4_0))); break;
            case Code.Ldc_I4_S: stack.Push(new Word(4, unchecked((uint)(sbyte)i.Operand))); break;
            case Code.Ldc_I4: stack.Push(new Word(4, unchecked((uint)(int)i.Operand))); break;
            case Code.Ldc_I8: stack.Push(new Word(8, unchecked((ulong)(long)i.Operand))); break;
            case Code.Conv_I8 or Code.Conv_I:
            {
                var word = (Word)stack.Peek();
                var bits = Top();
                stack.Push(new Word(8, word.Width == 4 ? unchecked((ulong)(long)(int)(uint)bits) : bits));
                break;
            }
            case Code.Conv_U8 or Code.Conv_U: stack.Push(new Word(8, Top())); break;
            case Code.Conv_I4 or Code.Conv_U4: stack.Push(new Word(4, Top() & 0xffffffff)); break;
            default: throw Unsupported(field, $"Its initializer uses an unsupported instruction: {i}");
        }
    }
}
