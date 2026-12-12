using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// A readonly primitive array field is stored once from `ldc n; newarr T`, then optionally filled by
// `dup; ldtoken data; call InitializeArray` or by `dup; ldc i; constant; stelem` runs.
internal static partial class StaticValues
{
    const string InitializeArray = "System.Void System.Runtime.CompilerServices.RuntimeHelpers::" +
        "InitializeArray(System.Array,System.RuntimeFieldHandle)";

    /// <summary>The largest array, in bytes, whose elements extraction writes into the Lean term.</summary>
    const int MaximumArrayBytes = 1 << 20;

    static Value ComputedArray(FieldDefinition field, Arrays.Element element, Context context,
        MethodDefinition constructor, IList<Instruction> code, int store)
    {
        if (context.LoadedDuringInitialization(field, constructor) is { } reader)
            throw Unsupported(field,
                $"It is loaded during initialization, in {reader.FullName}, which can change its elements.");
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
        for (var index = allocation + 1; index < store;)
            index = Fill(field, element, code, index, store, bytes);
        return new(field, null, [], bytes, ArrayElement: element.Expression);
    }

    // Applies the fill starting at `index` to `bytes` and returns the index after it.
    static int Fill(FieldDefinition field, Arrays.Element element, IList<Instruction> code, int index, int store,
        byte[] bytes)
    {
        if (code[index].OpCode.Code != Code.Dup || index + 1 >= store)
            throw Unsupported(field, $"Its array initializer uses an unsupported instruction: {code[index]}");
        if (code[index + 1].OpCode.Code == Code.Ldtoken)
        {
            if (index + 2 >= store || code[index + 2].OpCode.Code != Code.Call ||
                code[index + 2].Operand is not MethodReference call || call.FullName != InitializeArray ||
                code[index + 1].Operand is not FieldReference data || data.Resolve() is not { } blob ||
                (blob.Attributes & FieldAttributes.HasFieldRVA) == 0 || blob.InitialValue.Length != bytes.Length)
                throw Unsupported(field,
                    $"Its array is not filled by InitializeArray from data of its size: {code[index + 1]}");
            blob.InitialValue.CopyTo(bytes, 0);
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
        for (var b = 0; b < element.Width; b++) bytes[offset + b] = (byte)(value.Bits >> (8 * b));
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
}
