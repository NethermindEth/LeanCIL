using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// Track evaluation-stack widths across the admitted control-flow graph. Native values
// share 64-bit storage, but only metadata-proven native/int32 mixtures may widen.
internal static class NativeOperands
{
    internal enum Kind
    {
        Other, Word32, Word64, Native, Reference, NullObject, Object, Opaque, MethodPointer, MethodTable,
        NativeMethodTable,
        ArraySigned8, ArrayUnsigned8, ArraySigned16, ArrayUnsigned16, ArraySigned32, ArrayUnsigned32,
        ArraySigned64, ArrayUnsigned64, ArrayNativeInt, ArrayNativeUInt, ArrayBoolean, ArrayCharacter, ArrayComposite
    }

    internal sealed record Certificate(Dictionary<Instruction, StackType[]> Incoming, NativeDispatch Dispatch);

    /// <summary>
    /// A stack slot's type. A callable pointer or table is named by its metadata alone, so its kind is read from
    /// the metadata and cannot disagree with it.
    /// </summary>
    internal readonly record struct StackType
    {
        readonly Kind shape;

        internal StackType(Kind kind, LocalKind? metadata = null)
        {
            Metadata = metadata;
            shape = kind;
            if (CallableKind(metadata) is { } callable)
            {
                if (kind != callable)
                    throw new ArgumentException($"A {callable} slot is not of kind {kind}.", nameof(kind));
                shape = Kind.Other;
            }
            else if (kind is Kind.MethodPointer or Kind.MethodTable or Kind.NativeMethodTable)
                throw new ArgumentException($"A {kind} slot names its signature.", nameof(metadata));
        }

        internal LocalKind? Metadata { get; }

        internal Kind Kind => CallableKind(Metadata) ?? shape;

        internal bool IsValueArray => Kind is >= Kind.ArraySigned8 and <= Kind.ArrayComposite;

        /// <summary>The signature of a callable pointer or table.</summary>
        internal CallableSignature Signature => Metadata switch
        {
            LocalKind.MethodPointer pointer => pointer.Signature,
            LocalKind.MethodTable table => table.Signature,
            LocalKind.NativeMethodTable native => native.Signature,
            _ => throw new InvalidOperationException("The slot is not a callable pointer or table.")
        };

        static Kind? CallableKind(LocalKind? metadata) => metadata switch
        {
            LocalKind.MethodPointer => Kind.MethodPointer,
            LocalKind.MethodTable => Kind.MethodTable,
            LocalKind.NativeMethodTable => Kind.NativeMethodTable,
            _ => null
        };

        public static implicit operator StackType(Kind kind) => new(kind);
    }

    internal static bool ReferenceAddition(StackType left, StackType right) =>
        left == Kind.Reference && right.Kind is Kind.Word32 or Kind.Native ||
        right == Kind.Reference && left.Kind is Kind.Word32 or Kind.Native;

    internal static bool NativeTableAddition(StackType left, StackType right) =>
        left.Kind == Kind.NativeMethodTable && right.Kind is Kind.Word32 or Kind.Native ||
        right.Kind == Kind.NativeMethodTable && left.Kind is Kind.Word32 or Kind.Native;

    static StackType Type(TypeReference type)
    {
        if (ManagedPointers.Signature(type) is { } pointer)
            return CallableType(pointer, type is ArrayType);
        if (Arrays.Of(type) is { } array)
            return array.Kind == Kind.ArrayComposite || type is ArrayType buffer && EnumTypes.IsEnum(buffer.ElementType)
                ? new StackType(array.Kind, new LocalKind.Array(array)) : array.Kind;
        var reference = type is ByReferenceType;
        var value = reference ? ((ByReferenceType)type).ElementType : type;
        if (Spans.IsMemory(value))
            return new(reference ? Kind.Reference : Kind.Other,
                new LocalKind.ByteMemory(Spans.Writable(value), reference));
        if (Spans.Is(value) && value is GenericInstanceType span &&
            EnumTypes.IsEnum(span.GenericArguments[0]))
        {
            var element = Arrays.Storage(span.GenericArguments[0])!;
            return new(reference ? Kind.Reference : Kind.Other,
                new LocalKind.EnumSpan(element, Spans.Writable(value), reference));
        }
        return PrimitiveType(type);
    }

    // A specialized body returns exactly its declared kind, or a null literal for a class, array or method table result.
    // Lean's ScalarFlowValid accepts that null at every ret. The word64 and native mixture it also accepts stays refused.
    static bool SpecializedReturnFits(StackType actual, StackType declared) =>
        actual == declared || actual == Kind.NullObject && (declared.Kind is Kind.Object or Kind.MethodTable ||
            declared.Metadata is LocalKind.Array || Arrays.StackKind(declared.Kind) is not null);

    static StackType CallableType(IMethodSignature signature, bool table = false)
    {
        var evidence = new CallableSignature(signature);
        return table ? new(Kind.MethodTable, new LocalKind.MethodTable(evidence))
            : new(Kind.MethodPointer, new LocalKind.MethodPointer(evidence));
    }

    static StackType CallType(MethodReference method, FeatureProfile profile)
    {
        var result = CallReturnType.Resolve(method);
        if (result is RequiredModifierType { ModifierType.FullName:
            "System.Runtime.InteropServices.InAttribute", ElementType: ByReferenceType })
        {
            if (RuntimeModels.CallModel(method, profile) &&
                method.Name is "get_Item" or "GetPinnableReference" &&
                method.DeclaringType is GenericInstanceType
                    { ElementType.FullName: "System.Span`1" or "System.ReadOnlySpan`1" })
                return Kind.Reference;
        }
        return Type(MethodReturns.Runtime(result));
    }

    static StackType PrimitiveType(TypeReference type) => type is ByReferenceType or PointerType
        ? Kind.Reference : ObjectTypes.Reference(type) || ReferenceArrays.Is(type) ? Kind.Object : Arrays.Of(type)?.Kind ??
        EnumTypes.Storage(type).MetadataType switch
    {
        MetadataType.IntPtr or MetadataType.UIntPtr => Kind.Native,
        MetadataType.Int64 or MetadataType.UInt64 => Kind.Word64,
        MetadataType.Boolean or MetadataType.Char or MetadataType.SByte or MetadataType.Byte or
            MetadataType.Int16 or MetadataType.UInt16 or MetadataType.Int32 or MetadataType.UInt32 => Kind.Word32,
        _ => Kind.Other
    };

    // A reference of a generic class instance or System.Object, which only a store, a type test or a null test takes.
    // A shared array pool is a call receiver instead, so it loads as an object.
    static bool UnnamedClassField(FieldReference field) =>
        OpaqueClassField(field) && FieldType(field) is GenericInstanceType or { MetadataType: MetadataType.Object } &&
        !ArrayPools.Reference(FieldType(field)) && !Lists.Reference(FieldType(field));

    // An object reference whose class is outside the model; it only ever reaches a field, a test or a comparison.
    static bool OpaqueClassField(FieldReference field) =>
        field.Resolve() is { IsStatic: false } && ObjectTypes.Is(field.DeclaringType) &&
        ObjectTypes.Opaque(FieldType(field));

    static TypeReference FieldType(FieldReference field) => field.Resolve() is { IsStatic: true }
        ? field.FieldType : MetadataValidation.InstanceFieldOf(field).Type;

    static bool Binary(Code code) => code is Code.Add or Code.Sub or Code.Mul or Code.Div or Code.Div_Un or
        Code.Rem or Code.Rem_Un or Code.And or Code.Or or Code.Xor or Code.Ceq or Code.Clt or Code.Clt_Un or
        Code.Cgt or Code.Cgt_Un or Code.Add_Ovf or Code.Add_Ovf_Un or Code.Sub_Ovf or Code.Sub_Ovf_Un or
        Code.Mul_Ovf or Code.Mul_Ovf_Un or Code.Beq or Code.Beq_S or Code.Bne_Un or Code.Bne_Un_S or
        Code.Bgt or Code.Bgt_S or Code.Bgt_Un or Code.Bgt_Un_S or Code.Bge or Code.Bge_S or Code.Bge_Un or Code.Bge_Un_S or
        Code.Blt or Code.Blt_S or Code.Blt_Un or Code.Blt_Un_S or Code.Ble or Code.Ble_S or Code.Ble_Un or Code.Ble_Un_S;

    internal static Certificate Certify(MethodDefinition method, IReadOnlySet<Instruction> reachable,
        FeatureProfile profile, IReadOnlySet<Instruction>? boundConstructors = null, bool monitor = false)
    {
        var dispatch = new NativeDispatch(method, reachable);
        InstructionIndex? indexByInstruction = null;
        var throws = Throws.Analyze(method, boundConstructors);
        var interpolations = Interpolations.Analyze(method);
        StackType Slot(TypeReference type, int? local = null) => dispatch.Kind(type, local) is { } kind
            ? kind is LocalKind.MethodTable table
                ? new(Kind.NativeMethodTable, new LocalKind.NativeMethodTable(table.Signature))
                : new(Kind.MethodPointer, kind)
            : monitor && MonitorEffects.IsGate(type) ? Kind.Object : Type(type);
        var incoming = new Dictionary<Instruction, StackType[]> { [method.Body.Instructions[0]] = [] };

        var pending = new Queue<Instruction>();
        pending.Enqueue(method.Body.Instructions[0]);
        // Catch and filter handlers and filter expressions start with the exception. Finally and fault start empty.
        foreach (var handler in method.Body.ExceptionHandlers)
        {
            incoming[handler.HandlerStart] = StackEffects.ReceivesException(handler) ? [Kind.Object] : [];
            pending.Enqueue(handler.HandlerStart);
            if (handler.FilterStart is { } filter)
            {
                incoming[filter] = [Kind.Object];
                pending.Enqueue(filter);
            }
        }
        while (pending.TryDequeue(out var instruction))
        {
            if (!reachable.Contains(instruction) || !incoming.TryGetValue(instruction, out var before)) continue;
            var stack = before.ToList();
            StackType Pop()
            {
                if (stack.Count == 0) throw new InvalidDataException("Invalid evaluation stack during native type analysis");
                var result = stack[^1];
                stack.RemoveAt(stack.Count - 1);
                return result;
            }

            var code = instruction.OpCode.Code;
            if (throws.ParameterNames.Contains(instruction))
            {
                stack.Add(Kind.Other);
            }
            else if (interpolations.Folded.Contains(instruction))
            {
                // AppendFormatted<T> reads its value here. The next handler address drops it.
                if (instruction.Operand is GenericInstanceMethod { GenericArguments: [var type] } &&
                    (stack.Count == 0 || stack[^1] != PrimitiveType(type)))
                {
                    throw new InvalidDataException($"Invalid interpolated value stack type: {instruction}");
                }
                if (interpolations.Consumed.Contains(instruction))
                {
                    Pop();
                }
                if (interpolations.Results.Contains(instruction))
                {
                    stack.Add(Kind.Object);
                }
            }
            else if (code is Code.Stloc or Code.Stloc_S or Code.Stloc_0 or Code.Stloc_1 or Code.Stloc_2 or
                Code.Stloc_3 && dispatch.Kind(method.Body.Variables[FeatureConstants.Local(instruction)].VariableType,
                    FeatureConstants.Local(instruction)) is not null)
            {
                var local = method.Body.Variables[FeatureConstants.Local(instruction)];
                if (Pop() != Slot(local.VariableType, local.Index))
                    throw new InvalidDataException("Native callable local requires authenticated pointer provenance");
            }
            else if (code == Code.Add && stack.Count >= 2 && NativeTableAddition(stack[^2], stack[^1]))
            {
                var right = Pop();
                var left = Pop();
                stack.Add(left.Kind == Kind.NativeMethodTable ? left : right);
            }
            else if (code == Code.Ldind_I && stack.Count > 0 && stack[^1].Kind == Kind.NativeMethodTable)
            {
                var table = Pop();
                stack.Add(new(Kind.MethodPointer,
                    new LocalKind.MethodPointer(table.Signature)));
            }
            else if (code == Code.Localloc)
            {
                if (stack.Count != 1 || Pop().Kind is not (Kind.Word32 or Kind.Native))
                    throw new InvalidDataException("localloc requires only an int32 or native byte count");
                stack.Add(Kind.Reference);
            }
            else if (code == Code.Conv_U && stack.Count != 0 && stack[^1].Kind == Kind.Reference)
            {
                // Only a plain local reference qualifies. A tagged span or memory home retains its metadata.
                if (stack[^1] != Kind.Reference ||
                    !Spans.LocalPointer(instruction, indexByInstruction ??= new InstructionIndex(method),
                        profile.Architecture))
                    throw new InvalidDataException($"Unsupported conv.u of a reference: {instruction}");
            }
            else if (code is Code.Cpblk or Code.Initblk)
            {
                var count = Pop();
                var source = Pop();
                var destination = Pop();
                if (count != Kind.Word32 || destination != Kind.Reference ||
                    source != (code == Code.Cpblk ? Kind.Reference : Kind.Word32))
                    throw new InvalidDataException($"Unsupported block memory operand types: {instruction}");
            }
            else if (code is Code.Shl or Code.Shr or Code.Shr_Un)
            {
                var count = Pop();
                var value = Pop();
                if (count.Kind is not (Kind.Word32 or Kind.Native) ||
                    value.Kind is not (Kind.Word32 or Kind.Word64 or Kind.Native))
                    throw new InvalidDataException($"Unsupported shift operand types: {instruction}");
                stack.Add(value);
            }
            else if (Binary(code))
            {
                var right = Pop();
                var left = Pop();
                bool arrayOperand = left.IsValueArray || right.IsValueArray;
                if (arrayOperand || left.Kind == Kind.Opaque || right.Kind == Kind.Opaque)
                {
                    bool equality = code is Code.Ceq or Code.Beq or Code.Beq_S or Code.Bne_Un or Code.Bne_Un_S;
                    bool nullTest = right == Kind.NullObject && (equality || code == Code.Cgt_Un) ||
                        left == Kind.NullObject && equality;
                    if (!nullTest)
                        throw new InvalidDataException(arrayOperand
                            ? "Value arrays support only comparisons with null. " +
                                $"Array identity is not modelled: {instruction}"
                            : $"Opaque field references support only comparisons with null: {instruction}");
                }
                var referenceOffset = code == Code.Add ? ReferenceAddition(left, right) :
                    code == Code.Sub && left == Kind.Reference && right.Kind is Kind.Word32 or Kind.Native;
                var referenceDifference = code == Code.Sub && left == Kind.Reference && right == Kind.Reference;
                if (code is Code.Add or Code.Sub && (left == Kind.Reference || right == Kind.Reference) &&
                    !referenceOffset && !referenceDifference)
                    throw new InvalidDataException($"Unsupported reference arithmetic operand types: {instruction}");
                var native = !referenceOffset && (left == Kind.Native || right == Kind.Native);
                if (native && (left.Kind is not (Kind.Native or Kind.Word32) || right.Kind is not (Kind.Native or Kind.Word32)))
                    throw new InvalidDataException($"Unsupported native operand mixture: {instruction}");
                if (native && left != right)
                {
                    // CoreCLR widens an int32 constant differently from an argument
                    // here; inlining can change that provenance. Require explicit
                    // conversion instead of encoding a JIT-context-dependent rule.
                    if (code is Code.Bne_Un or Code.Bne_Un_S or Code.Bgt_Un or Code.Bgt_Un_S or
                        Code.Bge_Un or Code.Bge_Un_S or Code.Blt_Un or Code.Blt_Un_S or Code.Ble_Un or Code.Ble_Un_S)
                        throw new InvalidDataException($"Unsupported mixed native/int32 unsigned branch; insert explicit conv.i or conv.u: {instruction}");

                }
                if (instruction.OpCode.FlowControl != FlowControl.Cond_Branch)
                    stack.Add(code is Code.Ceq or Code.Clt or Code.Clt_Un or Code.Cgt or Code.Cgt_Un ? Kind.Word32 :
                        referenceOffset ? Kind.Reference : referenceDifference || native ? Kind.Native :
                        left == right ? left : Kind.Other);
            }
            else if (code == Code.Dup)
            {
                var value = Pop();
                stack.Add(value);
                stack.Add(value);
            }
            else if (code == Code.Ldftn)
                stack.Add(CallableType((MethodReference)instruction.Operand));
            else if (code == Code.Calli)
            {
                var signature = (Mono.Cecil.CallSite)instruction.Operand;
                if (Pop() != CallableType(signature))
                    throw new InvalidDataException("Indirect call requires an exact-signature managed pointer");
                for (var index = 0; index < signature.Parameters.Count; index++) Pop();
                if (instruction.Previous?.OpCode.Code == Code.Tail && stack.Count != 0)
                    throw new InvalidDataException("Tail call requires exactly its arguments on the evaluation stack");
                if (signature.ReturnType.MetadataType != MetadataType.Void) stack.Add(Type(signature.ReturnType));
            }
            else if (code == Code.Ldelem_I && stack.Count >= 2 && stack[^2].Kind == Kind.MethodTable)
            {
                if (Pop().Kind is not (Kind.Word32 or Kind.Native))
                    throw new InvalidDataException("Managed table index must be an integer");
                var table = Pop();
                stack.Add(new(Kind.MethodPointer,
                    new LocalKind.MethodPointer(table.Signature)));
            }
            else if (code is Code.Call or Code.Callvirt or Code.Newobj)
            {
                var callee = (MethodReference)instruction.Operand;
                var arguments = new List<StackType>();
                for (var index = 0; index < callee.Parameters.Count + (code != Code.Newobj && callee.HasThis ? 1 : 0); index++)
                    arguments.Add(Pop());
                // The model tests a class instance or null; a value array or any other operand is not one.
                if (ArgumentGuards.IsNullGuard(callee) && arguments[1].Kind is not (Kind.Object or Kind.NullObject))
                    throw new InvalidDataException(
                        $"Unsupported ThrowIfNull argument that is not a class instance: {method.FullName}");
                // A generic class instance loaded from a field is opaque: only a store or a test takes it.
                if (code != Code.Newobj && callee.HasThis && arguments[^1].Kind == Kind.Opaque)
                    throw new InvalidDataException("Unsupported receiver loaded from a field: " + callee.FullName +
                        $" in {method.FullName}\n  A field of a generic class or System.Object type holds an " +
                        "opaque reference, which no call takes as its receiver.");
                if (code == Code.Newobj || MethodReturns.Runtime(callee.ReturnType).MetadataType != MetadataType.Void)
                    stack.Add(boundConstructors?.Contains(instruction) == true ? Kind.Object :
                        code == Code.Newobj ? Type(callee.DeclaringType) : CallType(callee, profile));
            }
            else if (code == Code.Throw)
            {
                var value = Pop();
                if (value.Kind is not (Kind.Object or Kind.NullObject) &&
                    !throws.Raises.ContainsKey(instruction))
                    throw new InvalidDataException(
                        $"Throw requires an object on the evaluation stack: {method.FullName}");
            }
            else if (code is Code.Leave or Code.Leave_S)
                stack.Clear();
            else if (code == Code.Ret)
            {
                var returned = MethodReturns.Runtime(method.ReturnType);
                var actual = returned.MetadataType != MetadataType.Void ? Pop() : Kind.Other;
                if (MethodSpecialization.Source(method) is not null && (stack.Count != 0 ||
                    (returned.MetadataType != MetadataType.Void && !SpecializedReturnFits(actual, Type(returned)))))
                    throw new InvalidDataException($"Unsupported generic return stack type: {method.FullName}");
            }
            else
            {
                var pops = StackEffects.FixedPops(instruction.OpCode) ??
                    throw new InvalidDataException($"Unsupported native stack effect: {instruction}");
                var popped = new List<StackType>();
                for (var index = 0; index < pops; index++) popped.Add(Pop());
                var pushes = instruction.OpCode.StackBehaviourPush;
                if (pushes != StackBehaviour.Push0)
                {
                    if (pushes is not (StackBehaviour.Push1 or StackBehaviour.Pushi or StackBehaviour.Pushi8 or
                        StackBehaviour.Pushr4 or StackBehaviour.Pushr8 or StackBehaviour.Pushref))
                        throw new InvalidDataException($"Unsupported native stack effect: {instruction}");
                    StackType result = code switch
                    {
                        Code.Ldarg_0 => Slot(MethodArguments.Type(method, 0)),
                        Code.Ldarg_1 => Slot(MethodArguments.Type(method, 1)),
                        Code.Ldarg_2 => Slot(MethodArguments.Type(method, 2)),
                        Code.Ldarg_3 => Slot(MethodArguments.Type(method, 3)),
                        Code.Ldarg or Code.Ldarg_S => Slot(MethodArguments.Type(method,
                            MethodArguments.Index(method, (ParameterDefinition)instruction.Operand))),
                        Code.Ldloc or Code.Ldloc_S or Code.Ldloc_0 or Code.Ldloc_1 or Code.Ldloc_2 or Code.Ldloc_3 =>
                            Slot(method.Body.Variables[FeatureConstants.Local(instruction)].VariableType,
                                FeatureConstants.Local(instruction)),
                        Code.Ldfld when UnnamedClassField((FieldReference)instruction.Operand) => Kind.Opaque,
                        Code.Ldfld when OpaqueClassField((FieldReference)instruction.Operand) => Kind.Object,
                        Code.Ldfld or Code.Ldsfld => Type(FieldType((FieldReference)instruction.Operand)),
                        Code.Ldobj or Code.Ldelem_Any or Code.Castclass or Code.Isinst =>
                            Type((TypeReference)instruction.Operand),
                        Code.Newarr => Type(new ArrayType((TypeReference)instruction.Operand)),
                        Code.Ldloca or Code.Ldloca_S =>
                            Type(new ByReferenceType(method.Body.Variables[
                                FeatureConstants.Local(instruction)].VariableType)),
                        Code.Ldarga or Code.Ldarga_S => Type(new ByReferenceType(MethodArguments.Type(method,
                            MethodArguments.Index(method, (ParameterDefinition)instruction.Operand)))),
                        // Ldflda of an enum span field pushes the kind its span members take as receiver.
                        Code.Ldflda => Type(new ByReferenceType(FieldType((FieldReference)instruction.Operand))),
                        Code.Ldsflda or Code.Localloc or Code.Ldelema => Kind.Reference,
                        Code.Ldlen or Code.Ldelem_I or Code.Ldind_I or Code.Conv_I or Code.Conv_U or Code.Conv_Ovf_I or Code.Conv_Ovf_I_Un or
                            Code.Conv_Ovf_U or Code.Conv_Ovf_U_Un => Kind.Native,
                        Code.Ldc_I8 or Code.Ldelem_I8 or Code.Ldind_I8 or Code.Conv_I8 or Code.Conv_U8 or Code.Conv_Ovf_I8 or
                            Code.Conv_Ovf_I8_Un or Code.Conv_Ovf_U8 or Code.Conv_Ovf_U8_Un => Kind.Word64,
                        Code.Ldtoken => Kind.Other,
                        Code.Ldnull => Kind.NullObject,
                        Code.Ldelem_Ref when popped[1].Kind is Kind.Object or Kind.NullObject => Kind.Object,
                        // A folded throw's message is never a value; any other literal is a string object.
                        Code.Ldstr => throws.Operands.Contains(instruction) ? Kind.Other : Kind.Object,
                        Code.Neg or Code.Not => popped[0],
                        // All remaining supported pushi encodings produce int32 (constants,
                        // narrow conversions, sizeof and narrow indirect loads).
                        _ => pushes == StackBehaviour.Pushi ? Kind.Word32 : Kind.Other
                    };
                    stack.Add(result);
                }
            }

            void Successor(Instruction? target)
            {
                if (target is null || !reachable.Contains(target)) return;
                if (incoming.TryGetValue(target, out var previous))
                {
                    if (!previous.SequenceEqual(stack))
                        throw new InvalidDataException($"Incompatible native stack types at {target}");
                }
                else
                {
                    incoming[target] = [.. stack];
                    pending.Enqueue(target);
                }
            }

            if (instruction.Operand is Instruction target) Successor(target);
            if (instruction.Operand is Instruction[] targets)
                foreach (var destination in targets) Successor(destination);
            if (instruction.OpCode.FlowControl is not (FlowControl.Return or FlowControl.Branch or FlowControl.Throw))
                Successor(instruction.Next);
        }
        return new Certificate(incoming, dispatch);
    }
}
