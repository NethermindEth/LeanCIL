using System.Globalization;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// A readonly primitive array field is stored once from `ldc n; newarr T`, then optionally filled by
// `dup; ldtoken data; call InitializeArray` alone or by `dup; ldc i; constant; stelem` runs.
// Lean reruns those instructions; the constructor's slice and the field data it names stay trusted.
internal static partial class StaticValues
{
    const string InitializeArray = "System.Void System.Runtime.CompilerServices.RuntimeHelpers::" +
        "InitializeArray(System.Array,System.RuntimeFieldHandle)";

    /// <summary>The largest array, in bytes, whose elements extraction writes into the Lean term.</summary>
    const int MaximumArrayBytes = 1 << 20;

    static Value ComputedArray(FieldDefinition field, Arrays.Element element, Context context,
        MethodDefinition constructor, IList<Instruction> code, int store)
    {
        if (!Encapsulated(field))
            throw Unsupported(field, "It is not private, so code outside its module can change its elements.");
        if (UnsafeAccessor(field.Module) is { } accessor)
            throw Unsupported(field, $"Its module declares an [UnsafeAccessor] method, {accessor.FullName}, " +
                "which can reach private fields without loading them.");
        if (context.LoadedDuringInitialization(field, constructor) is { } reader)
            throw Unsupported(field,
                $"It is loaded during initialization, in {reader.FullName}, which can change its elements.");
        if (context.UnsupportedArrayUse(field, constructor, element, out var written) is { } user)
            throw Unsupported(field, $"Its array has an unsupported use in {user.FullName}.");
        var allocation = store - 1;
        while (allocation >= 0 && code[allocation].OpCode.Code != Code.Newarr) allocation--;
        if (allocation < 1 || code[allocation].Operand is not TypeReference created ||
            created.FullName != ((ArrayType)field.FieldType).ElementType.FullName || !Constant(code[allocation - 1]))
            throw Unsupported(field, "Its value is not a new array of constant length.");
        var lengthStack = new Stack<Slot>();
        Step(code[allocation - 1], lengthStack, field);
        var length = unchecked((int)(uint)((Word)lengthStack.Pop()).Bits);
        if (length < 0 || (long)length * element.Width > MaximumArrayBytes)
            throw Unsupported(field, $"Its array length {length} is negative or exceeds {MaximumArrayBytes} bytes.");
        var bytes = new byte[length * element.Width];
        List<string> steps = [LeanStep(code[allocation - 1], field), LeanStep(code[allocation], field)];
        byte[]? data = null;
        for (var index = allocation + 1; index < store;)
            index = Fill(field, element, code, index, store, bytes, steps, ref data);
        // The initializer fixes the reference. After an element store only the caller knows its contents.
        if (written) return new(field, null, [], new byte[ObjectTypes.FieldSlot], Opaque: true);
        var dataTerm = data is null ? "" : ", data := some " + StaticData.LeanBytes(data);
        return new(field, null, [], bytes, ArrayElement: element.Expression,
            ArrayInitializer: $"{{ code := [{string.Join(", ", steps)}]{dataTerm} }}");
    }

    // Code outside the module could change the elements of an array it can load.
    static bool Encapsulated(FieldDefinition field) => field.IsPrivate ||
        (field.IsAssembly || field.IsFamilyAndAssembly) && field.Module.Assembly is { Modules.Count: 1 } assembly &&
        !assembly.CustomAttributes.Any(attribute =>
            attribute.AttributeType.FullName == "System.Runtime.CompilerServices.InternalsVisibleToAttribute");

    // Over-rejects: the accessor's target is not resolved.
    internal static MethodDefinition? UnsafeAccessor(ModuleDefinition module) =>
        module.GetTypes().SelectMany(type => type.Methods).FirstOrDefault(method => method.CustomAttributes.Any(
            attribute => attribute.AttributeType.FullName ==
                "System.Runtime.CompilerServices.UnsafeAccessorAttribute"));

    // Applies the fill starting at `index` to `bytes`, appends its Lean steps and returns the index after it.
    // InitializeArray is admitted only as the whole fill, which Lean copies over the allocated array.
    static int Fill(FieldDefinition field, Arrays.Element element, IList<Instruction> code, int index, int store,
        byte[] bytes, List<string> steps, ref byte[]? data)
    {
        if (code[index].OpCode.Code != Code.Dup || index + 1 >= store)
            throw Unsupported(field, $"Its array initializer uses an unsupported instruction: {code[index]}");
        if (code[index + 1].OpCode.Code == Code.Ldtoken)
        {
            if (index + 2 >= store || code[index + 2].OpCode.Code != Code.Call ||
                code[index + 2].Operand is not MethodReference call || call.FullName != InitializeArray ||
                !RuntimeModels.ExactScope(call.DeclaringType, PlatformAssemblies.SystemRuntime) ||
                code[index + 1].Operand is not FieldReference token || token.Resolve() is not { } blob ||
                (blob.Attributes & FieldAttributes.HasFieldRVA) == 0 || blob.InitialValue.Length != bytes.Length)
                throw Unsupported(field,
                    $"Its array is not filled by InitializeArray from data of its size: {code[index + 1]}");
            if (steps.Count != 2)
                throw Unsupported(field, "Its array is filled by InitializeArray together with other fills.");
            blob.InitialValue.CopyTo(bytes, 0);
            data = blob.InitialValue;
            return index + 3;
        }
        var stored = index + 1;
        while (stored < store && (Constant(code[stored]) || Conversion(code[stored]))) stored++;
        if (stored == store || StoredWidth(code[stored], element) != element.Width)
            throw Unsupported(field, $"Its array element store does not match its element type: {code[stored]}");
        var stack = new Stack<Slot>();
        for (var operand = index + 1; operand < stored; operand++) Step(code[operand], stack, field);
        if (stack.Count != 2 || stack.Pop() is not Word value || stack.Pop() is not Word position ||
            position.Width != 4 || value.Width != (element.Width == 8 ? 8 : 4))
            throw Unsupported(field, $"Its array element store has non-constant operands: {code[stored]}");
        var offset = (long)unchecked((int)(uint)position.Bits) * element.Width;
        if (offset < 0 || offset >= bytes.Length)
            throw Unsupported(field, $"Its array element store is out of bounds: {code[stored]}");
        if (data is not null)
            throw Unsupported(field, "Its array is filled by InitializeArray together with other fills.");
        for (var b = 0; b < element.Width; b++) bytes[offset + b] = (byte)(value.Bits >> (8 * b));
        for (var step = index; step <= stored; step++) steps.Add(LeanStep(code[step], field));
        return stored + 1;
    }

    static int? StoredWidth(Instruction store, Arrays.Element element) => store.OpCode.Code switch
    {
        Code.Stelem_I1 => 1,
        Code.Stelem_I2 => 2,
        Code.Stelem_I4 => 4,
        Code.Stelem_I8 => 8,
        Code.Stelem_I => element.Kind is NativeOperands.Kind.ArrayNativeInt or NativeOperands.Kind.ArrayNativeUInt
            ? 8 : null,
        Code.Stelem_Any when store.Operand is TypeReference type && Arrays.Primitive(type) == element => element.Width,
        _ => null
    };

    // The Lean `StaticArrayStep` of an instruction of the array's initializer.
    static string LeanStep(Instruction instruction, FieldDefinition field)
    {
        switch (instruction.OpCode.Code)
        {
            case Code.Dup: return ".dup";
            case Code.Conv_I8: return ".conv_i8";
            case Code.Conv_U8: return ".conv_u8";
            case Code.Conv_I4: return ".conv_i4";
            case Code.Conv_U4: return ".conv_u4";
            case Code.Conv_I: return ".conv_i";
            case Code.Conv_U: return ".conv_u";
            case Code.Stelem_I1: return ".stelem .i1";
            case Code.Stelem_I2: return ".stelem .i2";
            case Code.Stelem_I4: return ".stelem .i4";
            case Code.Stelem_I8: return ".stelem .i8";
            case Code.Stelem_I: return ".stelem .i";
            case Code.Newarr or Code.Stelem_Any:
                var type = GenericEvidence.RuntimePrimitive((TypeReference)instruction.Operand) ??
                    throw Unsupported(field, $"Its array element is not a runtime primitive: {instruction}");
                return instruction.OpCode.Code == Code.Newarr ? $".newarr ({type})" : $".stelem_any ({type})";
        }
        var stack = new Stack<Slot>();
        Step(instruction, stack, field);
        var word = (Word)stack.Pop();
        return (word.Width == 8 ? ".ldc_i8 " : ".ldc_i4 ") + word.Bits.ToString(CultureInfo.InvariantCulture);
    }
}
