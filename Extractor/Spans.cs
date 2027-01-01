using System.Diagnostics.CodeAnalysis;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// Span types, their element widths and the span members and constructors the runtime models cover.
internal static class Spans
{
    // Shape checks do not select an architecture or recompute aggregate layouts.
    internal static bool Is(TypeReference type) => IsMemory(type) ||
        type is GenericInstanceType span && span.ElementType.FullName is "System.Span`1" or "System.ReadOnlySpan`1" &&
        span.GenericArguments.Count == 1 &&
        Arrays.Storage(span.GenericArguments[0]) is not null;

    /// <summary>
    /// <c>Memory&lt;byte&gt;</c> or <c>ReadOnlyMemory&lt;byte&gt;</c>, stored as the byte view its <c>Span</c> gives.
    /// Only array-backed or empty memories can be built in extracted code.
    /// </summary>
    internal static bool IsMemory(TypeReference type) =>
        type is GenericInstanceType { GenericArguments.Count: 1 } memory &&
        memory.ElementType.FullName is "System.Memory`1" or "System.ReadOnlyMemory`1" &&
        memory.GenericArguments[0].MetadataType == MetadataType.Byte;

    internal static int? Width(TypeReference type, string architecture) => Is(type)
        ? ElementWidth(((GenericInstanceType)type).GenericArguments[0], architecture) : null;

    // A struct may have different sizes on x64 and ARM64.
    private sealed class ElementLayouts
    {
        internal readonly Dictionary<string, int> Widths = new(StringComparer.Ordinal);
    }

    internal static int? ElementWidth(TypeReference type, string architecture)
    {
        if (Arrays.Storage(type) is { Kind: not NativeOperands.Kind.ArrayComposite } primitive)
            return primitive.Width;
        if (MetadataValidation.IntegerVectorWidth(type) is { } vector) return vector;
        if (!MetadataValidation.IsAggregate(type, type.Module) || MetadataValidation.IsByRefLike(type)) return null;
        var widths = EnumTypes.Cached(type, _ => new ElementLayouts()).Widths;
        if (widths.TryGetValue(architecture, out var width)) return width;
        width = MetadataValidation.Layout(type, type.Module, architecture);
        widths.Add(architecture, width);
        return width;
    }
    internal static bool Writable(TypeReference type) =>
        type is GenericInstanceType { ElementType.FullName: "System.Span`1" or "System.Memory`1" };

    /// <summary>The array overloads of AsSpan preserve the identity and checked layout of the element.</summary>
    internal static bool ArrayExtension(MethodReference reference, string architecture)
    {
        if (!ArrayOverload(reference, "AsSpan", "System.Span`1") ||
            Arrays.Storage(((GenericInstanceMethod)reference).GenericArguments[0], architecture) is null) return false;
        RuntimeModels.ValidateSignature(reference, architecture);
        return true;
    }

    /// <summary>The byte-array overloads of AsMemory, which build a writable memory over the array.</summary>
    internal static bool MemoryExtension(MethodReference reference, string architecture)
    {
        if (!ArrayOverload(reference, "AsMemory", "System.Memory`1") ||
            ((GenericInstanceMethod)reference).GenericArguments[0].MetadataType != MetadataType.Byte) return false;
        RuntimeModels.ValidateSignature(reference, architecture);
        return true;
    }

    // `MemoryExtensions.<name><T>(T[] array[, int start[, int length]])` returning `<result><T>`.
    static bool ArrayOverload(MethodReference reference, string name, string result)
    {
        if (reference.Name != name || reference.DeclaringType is TypeSpecification ||
            reference.DeclaringType.FullName != "System.MemoryExtensions" ||
            reference.HasThis || reference.ExplicitThis ||
            !RuntimeModels.ExactScope(reference.DeclaringType, PlatformAssemblies.SystemMemory) ||
            reference is not GenericInstanceMethod { GenericArguments.Count: 1 } method ||
            method.ElementMethod.CallingConvention != MethodCallingConvention.Generic ||
            method.ElementMethod.GenericParameters.Count != 1 || method.Parameters.Count is < 1 or > 3)
            return false;

        var variable = method.ElementMethod.GenericParameters[0];
        return method.Parameters[0].ParameterType is ArrayType { IsVector: true } array &&
            array.ElementType == variable && method.ReturnType is GenericInstanceType view &&
            view.ElementType.FullName == result && view.GenericArguments.Count == 1 &&
            view.GenericArguments[0] == variable &&
            RuntimeModels.ExactScope(view.ElementType, PlatformAssemblies.SystemRuntime) &&
            method.Parameters.Skip(1).All(parameter => parameter.ParameterType.MetadataType == MetadataType.Int32 &&
                RuntimeModels.ExactScope(parameter.ParameterType, PlatformAssemblies.SystemRuntime));
    }

    /// <summary>
    /// <c>MemoryExtensions.SequenceEqual&lt;T&gt;</c> over two read-only spans of an integer element, whose equality
    /// is bitwise, so the model compares the views' bytes.
    /// </summary>
    internal static bool SequenceEqual(MethodReference reference, string architecture)
    {
        if (!MemoryExtensionsMethod(reference, "SequenceEqual", MetadataType.Boolean, out var method) ||
            method.Parameters.Count != 2 || !BitwiseEquatable(method.GenericArguments[0]))
            return false;

        var variable = method.ElementMethod.GenericParameters[0];
        if (!RuntimeSpanOf(method.Parameters[0].ParameterType, variable, readOnlyOnly: true) ||
            !RuntimeSpanOf(method.Parameters[1].ParameterType, variable, readOnlyOnly: true)) return false;
        RuntimeModels.ValidateSignature(reference, architecture);
        return true;
    }

    /// <summary>The single-value IndexOfAnyExcept overloads over a span or readonly span of integers.</summary>
    internal static bool Search(MethodReference reference, string architecture)
    {
        if (!MemoryExtensionsMethod(reference, "IndexOfAnyExcept", MetadataType.Int32, out var method) ||
            !BitwiseEquatable(method.GenericArguments[0]))
            return false;

        var variable = method.ElementMethod.GenericParameters[0];
        if (method.Parameters is not [{ ParameterType: var span }, { ParameterType: var value }] ||
            value != variable || !RuntimeSpanOf(span, variable, readOnlyOnly: false))
            return false;
        RuntimeModels.ValidateSignature(reference, architecture);
        return true;
    }

    /// <summary>The in-place <c>MemoryExtensions.Reverse</c> over a writable byte span.</summary>
    internal static bool Reverse(MethodReference reference, string architecture)
    {
        if (!MemoryExtensionsMethod(reference, "Reverse", MetadataType.Void, out var method) ||
            method.GenericArguments[0].MetadataType != MetadataType.Byte)
            return false;

        var variable = method.ElementMethod.GenericParameters[0];
        if (method.Parameters is not [{ ParameterType: GenericInstanceType span }] ||
            span.ElementType.FullName != "System.Span`1" || !RuntimeSpanOf(span, variable, readOnlyOnly: false))
            return false;
        RuntimeModels.ValidateSignature(reference, architecture);
        return true;
    }

    /// <summary>The integer element types whose equality is the equality of their bytes.</summary>
    static bool BitwiseEquatable(TypeReference element) => element.MetadataType is MetadataType.Char or
        MetadataType.SByte or MetadataType.Byte or MetadataType.Int16 or MetadataType.UInt16 or MetadataType.Int32 or
        MetadataType.UInt32 or MetadataType.Int64 or MetadataType.UInt64;

    static bool OwnerElement(TypeReference type) =>
        type is GenericParameter { Type: GenericParameterType.Type, Position: 0 };

    /// <summary>
    /// Whether <paramref name="reference"/> instantiates, with one type argument, a static generic method of
    /// System.Memory's <c>System.MemoryExtensions</c> named <paramref name="name"/> that returns
    /// <paramref name="returns"/>.
    /// </summary>
    static bool MemoryExtensionsMethod(MethodReference reference, string name, MetadataType returns,
        [NotNullWhen(true)] out GenericInstanceMethod? method)
    {
        method = reference as GenericInstanceMethod;
        return reference.Name == name && reference.DeclaringType is not TypeSpecification &&
            reference.DeclaringType.FullName == "System.MemoryExtensions" &&
            !reference.HasThis && !reference.ExplicitThis &&
            RuntimeModels.ExactScope(reference.DeclaringType, PlatformAssemblies.SystemMemory) &&
            method is { GenericArguments.Count: 1 } &&
            method.ElementMethod.CallingConvention == MethodCallingConvention.Generic &&
            method.ElementMethod.GenericParameters.Count == 1 &&
            method.ReturnType.MetadataType == returns;
    }

    /// <summary>
    /// Whether <paramref name="type"/> is System.Runtime's <c>ReadOnlySpan&lt;T&gt;</c>, or also <c>Span&lt;T&gt;</c>
    /// unless <paramref name="readOnlyOnly"/>, over the method type parameter <paramref name="variable"/>.
    /// </summary>
    static bool RuntimeSpanOf(TypeReference type, GenericParameter variable, bool readOnlyOnly) =>
        type is GenericInstanceType { GenericArguments: [var element] } span && element == variable &&
        (span.ElementType.FullName == "System.ReadOnlySpan`1" ||
            !readOnlyOnly && span.ElementType.FullName == "System.Span`1") &&
        RuntimeModels.ExactScope(span.ElementType, PlatformAssemblies.SystemRuntime);

    /// <summary>A supported span constructor at its original call site.</summary>
    internal static bool ConstructorOperation(MethodReference method, string architecture)
    {
        if (method.Name != ".ctor" || !method.HasThis || method.ExplicitThis || method.HasGenericParameters ||
            method is GenericInstanceMethod || method.CallingConvention != MethodCallingConvention.Default ||
            method.ReturnType.MetadataType != MetadataType.Void ||
            method.DeclaringType is not GenericInstanceType { GenericArguments.Count: 1 } owner ||
            owner.ElementType.FullName is not ("System.Span`1" or "System.ReadOnlySpan`1") && !IsMemory(owner) ||
            !RuntimeModels.ExactScope(owner.ElementType, PlatformAssemblies.SystemRuntime)) return false;
        var element = owner.GenericArguments[0];
        if (ElementWidth(element, architecture) is null) return false;
        var parameters = method.Parameters;
        var memory = IsMemory(owner);
        var supported = parameters switch
        {
            [{ ParameterType: ByReferenceType byref }] when !memory && OwnerElement(byref.ElementType) =>
                true,
            [{ ParameterType: PointerType { ElementType.MetadataType: MetadataType.Void } },
                { ParameterType.MetadataType: MetadataType.Int32 }] when !memory =>
                true,
            _ when parameters.Count is 1 or 3 && parameters[0].ParameterType is ArrayType { IsVector: true } array &&
                OwnerElement(array.ElementType) &&
                parameters.Skip(1).All(parameter => parameter.ParameterType.MetadataType == MetadataType.Int32) &&
                Arrays.Storage(element, architecture) is not null => true,
            _ => false
        };
        if (supported) RuntimeModels.ValidateSignature(method, architecture);
        return supported;
    }

    static bool DeclaredSpan(TypeReference type, string owner) =>
        type is GenericInstanceType { GenericArguments.Count: 1 } span &&
        span.ElementType.FullName == owner && OwnerElement(span.GenericArguments[0]);

    static bool ElementReference(TypeReference type, bool writable)
    {
        if (!writable)
        {
            if (type is not RequiredModifierType
                { ModifierType.FullName: "System.Runtime.InteropServices.InAttribute" } modifier) return false;
            type = modifier.ElementType;
        }
        return type is ByReferenceType reference && OwnerElement(reference.ElementType);
    }

    /// <summary>The element and access mode of a span created from a vector array at this site.</summary>
    internal static (Arrays.Element Element, bool Writable)? ArrayView(Instruction site, string architecture, bool wholeOnly = false)
    {
        if (site.Operand is not MethodReference method ||
            method.Parameters.Count == 0 || wholeOnly && method.Parameters.Count != 1 ||
            method.Parameters[0].ParameterType is not ArrayType { IsVector: true }) return null;
        if (site.OpCode.Code == Code.Call && method is GenericInstanceMethod extension &&
            ArrayExtension(extension, architecture))
            return (Arrays.Storage(extension.GenericArguments[0], architecture)!, true);
        if (method.DeclaringType is not GenericInstanceType owner) return null;
        if (site.OpCode.Code == Code.Newobj && ConstructorOperation(method, architecture) ||
            site.OpCode.Code == Code.Call && method.Name == "op_Implicit" && Member(method, architecture))
            return (Arrays.Storage(owner.GenericArguments[0], architecture)!, Writable(owner));
        return null;
    }

    /// <summary>The element width of the specified overload at an original, modelled span call.</summary>
    internal static int? MemberWidth(Instruction site, string name, int parameterCount, string architecture)
    {
        if (site.OpCode.Code != Code.Call || site.Operand is not MethodReference { DeclaringType: GenericInstanceType owner } method ||
            method.Name != name || method.Parameters.Count != parameterCount ||
            !Member(method, architecture)) return null;
        return ElementWidth(owner.GenericArguments[0], architecture);
    }

    /// <summary>A retained span member uses the element of its closed receiver.</summary>
    internal static bool Member(MethodReference method, string architecture)
    {
        if (method.DeclaringType is not GenericInstanceType { GenericArguments.Count: 1 } owner ||
            owner.ElementType.FullName is not ("System.Span`1" or "System.ReadOnlySpan`1") ||
            method.HasGenericParameters || method is GenericInstanceMethod || method.ExplicitThis ||
            method.CallingConvention != MethodCallingConvention.Default ||
            method.HasThis == (method.Name is "get_Empty" or "op_Implicit") ||
            !RuntimeModels.ExactScope(owner.ElementType, PlatformAssemblies.SystemRuntime)) return false;

        var name = owner.ElementType.FullName;
        var writable = Writable(owner);
        var parameters = method.Parameters;
        var result = method.ReturnType;
        var element = owner.GenericArguments[0];
        if (method.Name is not ("get_Item" or "get_Length" or "Slice" or "get_IsEmpty" or
            "GetPinnableReference" or "op_Implicit" or "get_Empty" or "Clear" or "Fill" or "CopyTo" or "TryCopyTo" or
            "ToArray"))
            return false;
        if (ElementWidth(element, architecture) is null) return false;
        var supported = method.Name switch
        {
            "Clear" when writable && parameters.Count == 0 && result.MetadataType == MetadataType.Void =>
                true,
            "Fill" when writable && parameters.Count == 1 && OwnerElement(parameters[0].ParameterType) &&
                result.MetadataType == MetadataType.Void => true,
            "CopyTo" or "TryCopyTo" when parameters.Count == 1 &&
                DeclaredSpan(parameters[0].ParameterType, "System.Span`1") &&
                result.MetadataType == (method.Name == "CopyTo" ? MetadataType.Void : MetadataType.Boolean) =>
                true,
            "get_Item" when parameters is [{ ParameterType.MetadataType: MetadataType.Int32 }] &&
                ElementReference(result, writable) => true,
            "get_Length" when parameters.Count == 0 && result.MetadataType == MetadataType.Int32 => true,
            "Slice" when parameters.Count is 1 or 2 && DeclaredSpan(result, name) &&
                parameters.All(parameter => parameter.ParameterType.MetadataType == MetadataType.Int32) =>
                true,
            "get_IsEmpty" when parameters.Count == 0 && result.MetadataType == MetadataType.Boolean =>
                true,
            "GetPinnableReference" when parameters.Count == 0 && ElementReference(result, writable) =>
                true,
            "get_Empty" when parameters.Count == 0 && DeclaredSpan(result, name) => true,
            "ToArray" when parameters.Count == 0 && result is ArrayType { IsVector: true } copy &&
                OwnerElement(copy.ElementType) && Arrays.Primitive(element) is not null => true,
            "op_Implicit" when parameters is [{ ParameterType: ArrayType { IsVector: true } array }] &&
                OwnerElement(array.ElementType) && DeclaredSpan(result, name) &&
                Arrays.Storage(element, architecture) is not null => true,
            _ => false
        };
        if (!supported && !(method.Name == "op_Implicit" && writable && parameters.Count == 1 &&
            DeclaredSpan(parameters[0].ParameterType, name) && DeclaredSpan(result, "System.ReadOnlySpan`1")))
            return false;
        RuntimeModels.ValidateSignature(method, architecture);
        return true;
    }

    /// <summary>
    /// A byte memory member: <c>Span</c>, <c>Length</c>, <c>IsEmpty</c>, <c>Slice</c>, <c>Empty</c>, the array
    /// conversion and the conversion of a writable memory to a read-only one.
    /// </summary>
    internal static bool MemoryMember(MethodReference method, string architecture)
    {
        if (!IsMemory(method.DeclaringType) || method.DeclaringType is not GenericInstanceType owner ||
            method.HasGenericParameters || method is GenericInstanceMethod || method.ExplicitThis ||
            method.CallingConvention != MethodCallingConvention.Default ||
            method.HasThis == (method.Name is "get_Empty" or "op_Implicit") ||
            !RuntimeModels.ExactScope(owner.ElementType, PlatformAssemblies.SystemRuntime)) return false;

        var name = owner.ElementType.FullName;
        var writable = Writable(owner);
        var parameters = method.Parameters;
        var result = method.ReturnType;
        var supported = method.Name switch
        {
            "get_Span" => parameters.Count == 0 &&
                DeclaredSpan(result, writable ? "System.Span`1" : "System.ReadOnlySpan`1"),
            "get_Length" => parameters.Count == 0 && result.MetadataType == MetadataType.Int32,
            "get_IsEmpty" => parameters.Count == 0 && result.MetadataType == MetadataType.Boolean,
            "Slice" => parameters.Count is 1 or 2 && DeclaredSpan(result, name) &&
                parameters.All(parameter => parameter.ParameterType.MetadataType == MetadataType.Int32),
            "get_Empty" => parameters.Count == 0 && DeclaredSpan(result, name),
            "op_Implicit" => parameters.Count == 1 &&
                (parameters[0].ParameterType is ArrayType { IsVector: true } array &&
                    OwnerElement(array.ElementType) && DeclaredSpan(result, name) ||
                writable && DeclaredSpan(parameters[0].ParameterType, name) &&
                    DeclaredSpan(result, "System.ReadOnlyMemory`1")),
            _ => false
        };
        if (!supported) return false;
        RuntimeModels.ValidateSignature(method, architecture);
        return true;
    }

    static readonly System.Runtime.CompilerServices.ConditionalWeakTable<MethodDefinition, HashSet<Instruction>>
        windows = new();

    /// <summary>
    /// The span constructor calls whose receiver is a span home: the address of a local or parameter of the
    /// constructed type, then one simple push per parameter, at most three, and no branch target after the address.
    /// </summary>
    internal static HashSet<Instruction> ConstructorCalls(MethodDefinition method) =>
        windows.GetValue(method, static method => Windows(method));

    static bool Push(Instruction i) => i.OpCode.Code is Code.Ldloc or Code.Ldloc_S or Code.Ldloc_0 or Code.Ldloc_1 or
        Code.Ldloc_2 or Code.Ldloc_3 or Code.Ldarg or Code.Ldarg_S or Code.Ldarg_0 or Code.Ldarg_1 or Code.Ldarg_2 or
        Code.Ldarg_3 or Code.Ldc_I4 or Code.Ldc_I4_S or Code.Ldc_I4_M1 or Code.Ldnull ||
        i.OpCode.Code is >= Code.Ldc_I4_0 and <= Code.Ldc_I4_8;

    /// <summary>A local address kept as a reference through conv.u for a span pointer constructor.</summary>
    internal static bool LocalPointer(Instruction conversion, InstructionIndex instructions, string architecture) =>
        conversion.Previous?.OpCode.Code is Code.Ldloca or Code.Ldloca_S && !instructions.IsTarget(conversion) &&
        conversion.Next is { Next: { OpCode.Code: Code.Newobj, Operand: MethodReference constructor } } length &&
        Push(length) && length.OpCode.Code != Code.Ldnull &&
        constructor.Parameters is [{ ParameterType: PointerType }, _] &&
        ConstructorOperation(constructor, architecture);

    /// <summary>The declared type of the local or parameter whose home <paramref name="address"/> pushes.</summary>
    internal static TypeReference? AddressedType(Instruction? address) => address switch
    {
        { OpCode.Code: Code.Ldloca or Code.Ldloca_S, Operand: VariableDefinition local } => local.VariableType,
        { OpCode.Code: Code.Ldarga or Code.Ldarga_S, Operand: ParameterDefinition parameter } =>
            parameter.ParameterType,
        _ => null
    };

    static HashSet<Instruction> Windows(MethodDefinition method)
    {
        var instructions = new InstructionIndex(method);
        HashSet<Instruction> calls = [];
        foreach (var call in method.Body.Instructions)
        {
            if (call is not { OpCode.Code: Code.Call, Operand: MethodReference { Name: ".ctor" } reference } ||
                !Is(reference.DeclaringType) || reference.Parameters.Count > 3 || instructions.IsTarget(call))
                continue;
            var address = call.Previous;
            var pushes = 0;
            while (pushes < reference.Parameters.Count && address is not null && Push(address) &&
                !instructions.IsTarget(address))
            {
                pushes++;
                address = address.Previous;
            }
            var signatures = StructuralSignatures.Current;
            if (pushes == reference.Parameters.Count && AddressedType(address) is { } addressed &&
                signatures.Type(addressed) == signatures.Type(reference.DeclaringType))
                calls.Add(call);
        }
        return calls;
    }
}
