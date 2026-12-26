using Mono.Cecil;

namespace Nethermind.LeanCIL;

internal static class RuntimeModels
{
    private static string Vector(int width, string element) => $"System.Runtime.Intrinsics.Vector{width}`1<{element}>";

    private static readonly int[] VectorWidths = [128, 256, 512];
    private static readonly string[] VectorElements =
    [
        "System.UInt64", "System.Int64", "System.UInt32", "System.Int32",
        "System.Byte", "System.Double", "System.Single"
    ];

    private const string Intrinsics = "System.Runtime.Intrinsics";
    private const string X86 = $"{Intrinsics}.X86";
    private const string Avx = $"{X86}.Avx";
    private const string Avx2 = $"{X86}.Avx2";
    private const string Avx512FVL = $"{X86}.Avx512F/VL";
    private const string Avx512DQ = $"{X86}.Avx512DQ";
    private const string V128Byte = $"{Intrinsics}.Vector128`1<System.Byte>";
    private const string V128UInt64 = $"{Intrinsics}.Vector128`1<System.UInt64>";
    private const string V128UInt32 = $"{Intrinsics}.Vector128`1<System.UInt32>";
    private const string V64UInt64 = $"{Intrinsics}.Vector64`1<System.UInt64>";
    private const string V64UInt32 = $"{Intrinsics}.Vector64`1<System.UInt32>";
    private const string V256Byte = $"{Intrinsics}.Vector256`1<System.Byte>";
    private const string V256UInt64 = $"{Intrinsics}.Vector256`1<System.UInt64>";
    private const string V256UInt32 = $"{Intrinsics}.Vector256`1<System.UInt32>";
    private const string V256Int32 = $"{Intrinsics}.Vector256`1<System.Int32>";
    private const string V256Int64 = $"{Intrinsics}.Vector256`1<System.Int64>";
    private const string V256Double = $"{Intrinsics}.Vector256`1<System.Double>";
    private const string V256Single = $"{Intrinsics}.Vector256`1<System.Single>";
    private const string V512UInt64 = $"{Intrinsics}.Vector512`1<System.UInt64>";
    internal const string X86DivRemSignature = "System.ValueTuple`2<System.UInt64,System.UInt64> " +
        $"{X86}.X86Base/X64::DivRem(System.UInt64,System.UInt64,System.UInt64)";
    private const string Unsafe = "System.Runtime.CompilerServices.Unsafe";

    /// <summary>Whether a scope is the row that names <paramref name="platform"/>, column for column.</summary>
    internal static bool ExactScope(TypeReference type, AssemblyName platform) =>
        type.Scope is AssemblyNameReference && AssemblyName.OfScope(type, IdentityImage(type)) == platform;

    // A primitive's own TypeDef occurs as the signature element inside CoreLib itself.
    internal static bool CoreIntegerDefinition(TypeReference type) =>
        type is TypeDefinition { IsValueType: true, DeclaringType: null, Namespace: "System",
            BaseType: TypeDefinition { Namespace: "System", Name: "ValueType", DeclaringType: null } parent } &&
        parent.Module == type.Module && type.MetadataType is not (MetadataType.Single or MetadataType.Double) &&
        PrimitiveType.OfElementType(type.MetadataType) is { } primitive && primitive.Name == type.Name &&
        PinnedAssemblies.Active is { } pins &&
        AssemblyName.OfScope(type, pins.IdentityMetadata(type.Module)) == PlatformAssemblies.CoreLibrary;

    /// <summary>
    /// The instance fields of the CoreLib generic struct that <paramref name="instance"/> closes, after checking the
    /// resolved definition's name, CoreLib identity, layout kind, arity and missing packing and size.
    /// </summary>
    internal static FieldDefinition[] CoreLibraryStructFields(GenericInstanceType instance, string fullName,
        int arity, bool sequential)
    {
        var definition = instance.ElementType.Resolve() ??
            throw new InvalidDataException($"Unresolved aggregate: {instance.FullName}");
        if (!instance.IsValueType || !instance.ElementType.IsValueType || !definition.IsValueType ||
            (sequential ? !definition.IsSequentialLayout : !definition.IsAutoLayout) ||
            definition.FullName != fullName || PinnedAssemblies.Active is not { } pins ||
            AssemblyName.OfScope(definition, pins.IdentityMetadata(definition.Module)) !=
                PlatformAssemblies.CoreLibrary ||
            definition.BaseType is not { FullName: "System.ValueType" } ||
            definition.GenericParameters.Count != arity || definition.PackingSize > 0 || definition.ClassSize > 0)
            throw new InvalidDataException($"Unsupported aggregate layout: {instance.FullName}");
        return [.. definition.Fields.Where(field => !field.IsStatic)];
    }

    static MetadataImage IdentityImage(TypeReference type) =>
        (PinnedAssemblies.Active ?? throw new InvalidDataException("Type identity without a pinned module image"))
        .IdentityMetadata(type.Module);

    internal static bool SupportedType(TypeReference type)
    {
        string name = type.FullName;
        return name is "System.UInt32" or "System.Byte" or "System.UIntPtr" or "System.IntPtr" or
            "System.RuntimeFieldHandle" || Spans.Is(type) ||
            (type is ByReferenceType byRef && SupportedType(byRef.ElementType)) ||
            IsSupportedVector(name);
    }

    private static bool IsSupportedVector(string name) =>
        VectorWidths.Any(width => VectorElements.Any(element => name == Vector(width, element)));

    internal static bool HasRuntimeValueTypeBase(TypeDefinition type) =>
        type.BaseType is { FullName: "System.ValueType" } parent &&
        ExactScope(parent, PlatformAssemblies.SystemRuntime);

    internal static void ValidateTypeIdentity(TypeReference type, ModuleDefinition module,
        string architecture = "scalar")
    {
        if (CoreIntegerDefinition(type)) return;
        if (PinnedAssemblies.Declares(type, module) && type.IsValueType && type is not TypeSpecification)
        {
            if (EnumTypes.IsEnum(type)) EnumTypes.Storage(type);
            else MetadataValidation.Layout(type, module, architecture);
            return;
        }
        if (type is GenericParameter) return;
        if (GenericStructs.Is(type) && type is GenericInstanceType closedStruct)
        {
            foreach (var argument in closedStruct.GenericArguments)
                ValidateTypeIdentity(argument, module, architecture);
            MetadataValidation.Layout(type, module, architecture);
            return;
        }
        if (type is GenericInstanceType generic)
        {
            if (generic.IsValueType != generic.ElementType.IsValueType)
                throw new InvalidDataException(
                    $"Unsupported type identity: {generic.FullName} (generic value-type encoding)");
            ValidateTypeIdentity(generic.ElementType, module, architecture);
            foreach (TypeReference argument in generic.GenericArguments)
                ValidateTypeIdentity(argument, module, architecture);
            return;
        }
        if (type is TypeSpecification specification)
        {
            if (type is RequiredModifierType required)
                ValidateTypeIdentity(required.ModifierType, module, architecture);
            if (type is OptionalModifierType optional)
                ValidateTypeIdentity(optional.ModifierType, module, architecture);
            ValidateTypeIdentity(specification.ElementType, module, architecture);
            return;
        }
        bool expectedValueType = IsModeledValueType(type.FullName);
        var expectedScope = DefiningAssembly(type.FullName);
        bool valid = type.IsValueType == expectedValueType && ExactScope(type, expectedScope) &&
            (type.FullName != "System.Void" || type.MetadataType == MetadataType.Void);
        if (!valid) throw new InvalidDataException($"Unsupported type identity: {type.FullName} [{type.Scope}]");
    }

    private static bool IsModeledValueType(string name) => name is "System.UInt64" or "System.Int64" or
        "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char" or
        "System.UInt32" or "System.Int32" or "System.Byte" or "System.Boolean" or "System.Double" or "System.Single" or
        "System.IntPtr" or "System.UIntPtr" or "System.ReadOnlySpan`1" or "System.Span`1" or
        "System.ReadOnlyMemory`1" or "System.Memory`1" or "System.RuntimeFieldHandle" or
        "System.Runtime.Intrinsics.Vector64`1" or "System.Runtime.Intrinsics.Vector128`1" or
        "System.Runtime.Intrinsics.Vector256`1" or "System.Runtime.Intrinsics.Vector512`1" or
        "System.ValueTuple`2" or "System.ValueTuple`3" or "System.Nullable`1" or WideIntegers.Name;

    private static AssemblyName DefiningAssembly(string name) =>
        name is "System.Buffers.Binary.BinaryPrimitives" or "System.MemoryExtensions"
            ? PlatformAssemblies.SystemMemory :
        name == "System.Collections.Generic.List`1" ? PlatformAssemblies.SystemCollections :
        name.StartsWith("System.Runtime.Intrinsics.", StringComparison.Ordinal)
            ? PlatformAssemblies.SystemRuntimeIntrinsics : PlatformAssemblies.SystemRuntime;

    internal static void ValidateSignature(MethodReference reference, string architecture = "scalar")
    {
        ValidateTypeIdentity(reference.DeclaringType, reference.Module, architecture);
        ValidateTypeIdentity(reference.ReturnType, reference.Module, architecture);
        foreach (ParameterDefinition parameter in reference.Parameters)
            ValidateTypeIdentity(parameter.ParameterType, reference.Module, architecture);
        if (reference is GenericInstanceMethod generic)
            foreach (TypeReference argument in generic.GenericArguments)
                ValidateTypeIdentity(argument, reference.Module, architecture);
    }

    /// <summary>
    /// <c>call System.Object::.ctor()</c> on the receiver of an admitted class constructor. The runtime's
    /// constructor has no effect on an instance, so the model only pops the receiver.
    /// </summary>
    internal static bool ObjectConstructor(MethodReference reference) =>
        reference is { Name: ".ctor", HasThis: true, ExplicitThis: false, Parameters.Count: 0 } &&
        reference is not GenericInstanceMethod && reference.CallingConvention == MethodCallingConvention.Default &&
        reference.ReturnType.MetadataType == MetadataType.Void &&
        reference.DeclaringType is { FullName: "System.Object" } owner &&
        ExactScope(owner, PlatformAssemblies.SystemRuntime);

    /// <summary>A modelled <c>newobj</c> of a span, nullable integer, value tuple or string.</summary>
    internal static bool NewobjModel(MethodReference reference, string architecture) =>
        Spans.ConstructorOperation(reference, architecture) || Nullables.Member(reference, true, architecture) ||
        ValueTuples.Constructor(reference, architecture) || StringModels.FillConstructor(reference, architecture);

    /// <summary>
    /// <c>RuntimeHelpers.TryEnsureSufficientExecutionStack()</c>. The model has no stack depth, so each call answers
    /// with the next outcome the caller supplies.
    /// </summary>
    internal static bool StackProbe(MethodReference reference) =>
        reference is { Name: "TryEnsureSufficientExecutionStack", HasThis: false, ExplicitThis: false,
            HasGenericParameters: false, Parameters.Count: 0 } &&
        reference is not GenericInstanceMethod && reference.CallingConvention == MethodCallingConvention.Default &&
        reference.ReturnType.MetadataType == MetadataType.Boolean &&
        reference.DeclaringType is { FullName: "System.Runtime.CompilerServices.RuntimeHelpers" } owner &&
        ExactScope(owner, PlatformAssemblies.SystemRuntime);

    /// <summary>
    /// <c>CompareTo(T)</c> on a primitive integer <c>T</c>, called on a reference to the receiver.
    /// <c>CompareTo(object)</c> and the native integers are not modelled.
    /// </summary>
    internal static bool PrimitiveCompare(MethodReference reference, string architecture)
    {
        if (reference is not { Name: "CompareTo", HasThis: true, ExplicitThis: false, Parameters.Count: 1 } ||
            reference is GenericInstanceMethod ||
            reference.CallingConvention != MethodCallingConvention.Default ||
            !ExactScope(reference.DeclaringType, PlatformAssemblies.SystemRuntime)) return false;
        var owner = reference.DeclaringType.FullName;
        if (!Array.Exists(MathIntegers, integer => integer.Type == owner && integer.Type is not
                ("System.IntPtr" or "System.UIntPtr")) ||
            reference.ReturnType.FullName != "System.Int32" ||
            reference.Parameters[0].ParameterType.FullName != owner) return false;
        ValidateSignature(reference, architecture);
        return true;
    }

    /// <summary>
    /// A modelled call keeps its method operand. The model checks the bound signature and the selected profile.
    /// </summary>
    internal static bool CallModel(MethodReference reference, FeatureProfile profile)
    {
        if (Nullables.Member(reference, false, profile.Architecture)) return true;
        if (ArrayPools.CallModel(reference, Mono.Cecil.Cil.Code.Call))
        {
            return true;
        }
        if (FeatureProfile.PlatformConstant(reference) is not null) return true;
        if (FeatureProfile.Getter(reference) is not null) return true;
        if (ReferenceQueries.Constant(reference, profile.Architecture) is not null) return true;
        if (ArgumentGuards.CallModel(reference, profile.Architecture)) return true;
        if (PrimitiveCompare(reference, profile.Architecture)) return true;
        if (Spans.ArrayExtension(reference, profile.Architecture)) return true;
        if (Spans.SequenceEqual(reference, profile.Architecture)) return true;
        if (Spans.Search(reference, profile.Architecture)) return true;
        if (Spans.Reverse(reference, profile.Architecture)) return true;
        if (Spans.Member(reference, profile.Architecture)) return true;
        if (Spans.MemoryExtension(reference, profile.Architecture)) return true;
        if (Spans.MemoryMember(reference, profile.Architecture)) return true;
        if (Spans.ConstructorOperation(reference, profile.Architecture))
            return true;
        if (Arrays.Fill(reference, profile.Architecture)) return true;
        if (Arrays.Empty(reference, profile.Architecture)) return true;
        if (StaticSpanModel(reference, profile.Architecture)) return true;
        if (MarshalModels.CallModel(reference, profile.Architecture)) return true;
        if (BinaryModels.CallModel(reference, profile.Architecture)) return true;
        if (ObjectConstructor(reference)) return true;
        if (StackProbe(reference)) return true;
        if (VectorModel(reference, profile))
        {
            ValidateSignature(reference, profile.Architecture);
            if (ValueTuples.Is(reference.ReturnType))
                ValueTuples.RequirePair(reference.ReturnType, reference.Module, profile.Architecture);
            return true;
        }
        if (TruncatingConversions.Admits(reference, profile)) return true;
        if (BitModels.Admits(reference, profile)) return true;
        if (WideIntegers.Admits(reference, profile)) return true;
        if (UnsafeModels.CallModel(reference, profile.Architecture)) return true;
        if (reference.HasThis || reference.ExplicitThis || reference.HasGenericParameters ||
            reference is GenericInstanceMethod ||
            reference.CallingConvention != MethodCallingConvention.Default ||
            !ExactScope(reference.DeclaringType, PlatformAssemblies.SystemRuntime)) return false;
        var model = reference.FullName switch
        {
            $"System.Void {Unsafe}::CopyBlock(System.Byte&,System.Byte&,System.UInt32)" or
            $"System.Void {Unsafe}::CopyBlock(System.Void*,System.Void*,System.UInt32)" or
            $"System.Void {Unsafe}::CopyBlockUnaligned(System.Byte&,System.Byte&,System.UInt32)" or
            $"System.Void {Unsafe}::CopyBlockUnaligned(System.Void*,System.Void*,System.UInt32)" or
            $"System.Void {Unsafe}::InitBlock(System.Byte&,System.Byte,System.UInt32)" or
            $"System.Void {Unsafe}::InitBlock(System.Void*,System.Byte,System.UInt32)" or
            $"System.Void {Unsafe}::InitBlockUnaligned(System.Byte&,System.Byte,System.UInt32)" or
            $"System.Void {Unsafe}::InitBlockUnaligned(System.Void*,System.Byte,System.UInt32)" =>
                true,
            _ => IntegerMathCalls.Contains(reference.FullName)
        };
        if (!model) return false;
        ValidateSignature(reference, profile.Architecture);
        if (ValueTuples.Is(reference.ReturnType))
            ValueTuples.RequirePair(reference.ReturnType, reference.Module, profile.Architecture);
        return model;
    }

    private static readonly TypeLevel RuntimeHelpers = new(MetadataName.OfText("System.Runtime.CompilerServices"),
        MetadataName.OfText("RuntimeHelpers"));
    private static readonly TypeLevel ReadOnlySpan =
        new(MetadataName.OfText("System"), MetadataName.OfText("ReadOnlySpan`1"));
    private static readonly TypeLevel FieldHandle =
        new(MetadataName.OfText("System"), MetadataName.OfText("RuntimeFieldHandle"));

    /// <summary>The runtime field handle supplies a readonly span over primitive or enum storage.</summary>
    internal static bool StaticSpanModel(MethodReference reference, string architecture)
    {
        if (reference is not GenericInstanceMethod { Name: "CreateSpan", GenericArguments.Count: 1 } method ||
            method.HasThis || method.ExplicitThis || method.ElementMethod.GenericParameters.Count != 1 ||
            method.ElementMethod.CallingConvention != MethodCallingConvention.Generic ||
            method.DeclaringType is TypeSpecification || method.Parameters.Count != 1 ||
            method.ReturnType is not GenericInstanceType { GenericArguments.Count: 1 } result ||
            result.GenericArguments[0] != method.ElementMethod.GenericParameters[0]) return false;
        var runtime = PlatformAssemblies.SystemRuntime;
        var handle = method.Parameters[0].ParameterType;
        if (handle is TypeSpecification || !IdentityRows.TopLevelMatches(handle, FieldHandle, runtime) ||
            !IdentityRows.TopLevelMatches(method.DeclaringType, RuntimeHelpers, runtime) ||
            !IdentityRows.TopLevelMatches(result.ElementType, ReadOnlySpan, runtime)) return false;
        var element = method.GenericArguments[0];
        if (Arrays.Primitive(element) is null && !EnumTypes.IsEnum(element)) return false;
        ValidateSignature(reference, architecture);
        return Spans.ElementWidth(element, architecture) is not null;
    }

    internal static void ValidateCallScope(MethodReference reference)
    {
        if (reference.ExplicitThis || reference.CallingConvention == MethodCallingConvention.VarArg ||
            reference.HasThis != (reference.Name == ".ctor")) return;
        if (PlatformAssemblies.Claimed(AssemblyName.OfScope(
                reference.DeclaringType, IdentityImage(reference.DeclaringType))) is { } platform &&
            !ExactScope(reference.DeclaringType, platform))
            throw new InvalidDataException(
                $"Unsupported runtime assembly scope: {reference.FullName} [{reference.DeclaringType.Scope}]");
    }

    internal static readonly (string Type, int Width, bool Signed)[] MathIntegers =
    [
        ("System.SByte", 8, true), ("System.Byte", 8, false),
        ("System.Int16", 16, true), ("System.UInt16", 16, false),
        ("System.Int32", 32, true), ("System.UInt32", 32, false),
        ("System.Int64", 64, true), ("System.UInt64", 64, false),
        ("System.IntPtr", 64, true), ("System.UIntPtr", 64, false)
    ];
    private static readonly (string Name, int Arity)[] MathOperations =
        [("Min", 2), ("Max", 2), ("Clamp", 3), ("Abs", 1), ("Sign", 1)];

    // Vector helpers must bind a static declaration in the exact intrinsics assembly.
    static bool VectorModel(MethodReference reference, FeatureProfile profile)
    {
        var convention = reference is GenericInstanceMethod
            ? MethodCallingConvention.Generic : MethodCallingConvention.Default;
        if (reference.HasThis || reference.ExplicitThis || reference.CallingConvention != convention ||
            !ExactScope(reference.DeclaringType, PlatformAssemblies.SystemRuntimeIntrinsics)) return false;
        if (reference is GenericInstanceMethod generic &&
            generic.GenericArguments.Count != generic.ElementMethod.GenericParameters.Count) return false;
        if (reference is not GenericInstanceMethod && reference.HasGenericParameters) return false;
        string signature = reference.FullName;
        if (VectorHelperSignatures.Contains(signature)) return true;
        if (signature == $"{V128UInt64} {Intrinsics}.Vector128::CreateScalarUnsafe(System.UInt64)")
            return true;
        foreach (int width in new[] { 128, 256 })
        {
            string element = $"!!0 {Intrinsics}.Vector{width}::GetElement<System.UInt64>";
            if (signature == $"{element}({Vector(width, "!!0")},System.Int32)")
                return true;
        }
        return HardwareModel(signature, profile);
    }

    private static readonly HashSet<string> IntegerMathCalls = BuildIntegerMathCalls();

    /// <summary>Whether a modelled call binds an integer absolute-value overload.</summary>
    internal static bool IntegerAbs(MethodReference reference) =>
        reference.Name == "Abs" && IntegerMathCalls.Contains(reference.FullName) &&
        ExactScope(reference.DeclaringType, PlatformAssemblies.SystemRuntime);

    // The call retains its complete operand. Lean selects the operation for the checked overload.
    private static HashSet<string> BuildIntegerMathCalls()
    {
        var calls = new HashSet<string>(StringComparer.Ordinal)
        {
            "System.UInt64 System.Math::BigMul(System.UInt32,System.UInt32)",
            "System.Int64 System.Math::BigMul(System.Int32,System.Int32)",
            "System.UInt64 System.Math::BigMul(System.UInt64,System.UInt64,System.UInt64&)",
            "System.Int64 System.Math::BigMul(System.Int64,System.Int64,System.Int64&)",
            "System.Int32 System.Math::DivRem(System.Int32,System.Int32,System.Int32&)",
            "System.Int64 System.Math::DivRem(System.Int64,System.Int64,System.Int64&)"
        };
        foreach (var (type, _, signed) in MathIntegers)
        {
            calls.Add($"System.ValueTuple`2<{type},{type}> System.Math::DivRem({type},{type})");
            foreach (var (name, arity) in MathOperations)
            {
                if (!signed && arity == 1) continue;
                var result = name == "Sign" ? "System.Int32" : type;
                var parameters = string.Join(",", Enumerable.Repeat(type, arity));
                calls.Add($"{result} System.Math::{name}({parameters})");
                calls.Add($"{result} {type}::{name}({parameters})");
            }
        }
        return calls;
    }

    private static readonly HashSet<string> PortableVectorSignatures = BuildPortableVectorSignatures();

    // Exact signatures of the lane-independent integer vector members admitted on every profile.
    private static HashSet<string> BuildPortableVectorSignatures()
    {
        var signatures = new HashSet<string>(StringComparer.Ordinal);
        foreach (var width in new[] { 128, 256, 512 })
        {
            var genericVector = Vector(width, "!!0");
            var memberVector = Vector(width, "!0");
            var owner = $"System.Runtime.Intrinsics.Vector{width}";
            foreach (var element in new[]
                { "System.Byte", "System.Int64", "System.UInt64", "System.UInt32", "System.Int32" })
            {
                var vectorOwner = Vector(width, element);
                foreach (var name in new[] { "op_BitwiseAnd", "op_BitwiseOr", "op_ExclusiveOr" })
                    signatures.Add($"{memberVector} {vectorOwner}::{name}({memberVector},{memberVector})");
                signatures.Add($"{memberVector} {vectorOwner}::op_OnesComplement({memberVector})");
                signatures.Add($"System.Boolean {owner}::EqualsAll<{element}>({genericVector},{genericVector})");
                signatures.Add($"{memberVector} {vectorOwner}::get_Zero()");
                signatures.Add($"{memberVector} {vectorOwner}::get_AllBitsSet()");
            }
        }
        return signatures;
    }

    private static readonly HashSet<string> VectorHelperSignatures = BuildVectorHelperSignatures();

    // Every key fixes the open member declaration and the element used by the call.
    private static HashSet<string> BuildVectorHelperSignatures()
    {
        var signatures = new HashSet<string>(StringComparer.Ordinal);
        foreach (int width in VectorWidths)
        {
            var owner = $"{Intrinsics}.Vector{width}";
            var open = Vector(width, "!0");
            foreach (var element in new[] { "Byte", "Int32", "UInt32", "Int64", "UInt64" })
            {
                var vector = Vector(width, $"System.{element}");
                signatures.Add($"System.Boolean {vector}::op_Equality({open},{open})");
                if (width is 128 or 256)
                {
                    signatures.Add($"System.Int32 {vector}::get_Count()");
                    var source = Vector(width, "!!0");
                    foreach (var suffix in new[] { "", ",System.UIntPtr" })
                    {
                        signatures.Add($"{source} {owner}::LoadUnsafe<System.{element}>(!!0&{suffix})");
                        signatures.Add($"System.Void {owner}::StoreUnsafe<System.{element}>({source},!!0&{suffix})");
                    }
                }
            }
            if (width == 512)
            {
                signatures.Add($"{V512UInt64} {owner}::Create({V256UInt64},{V256UInt64})");
                continue;
            }
            foreach (var (element, count) in new[]
            {
                ("System.UInt64", 1), ("System.UInt64", width / 64), ("System.UInt32", width / 32)
            })
            {
                var parameters = string.Join(",", Enumerable.Repeat(element, count));
                signatures.Add($"{Vector(width, element)} {owner}::Create({parameters})");
            }
            var result = Vector(width, "!!0");
            foreach (var element in new[] { "System.Byte", "System.UInt64" })
            {
                signatures.Add($"{result} {owner}::Equals<{element}>({result},{result})");
                signatures.Add($"System.UInt32 {owner}::ExtractMostSignificantBits<{element}>({result})");
            }
            signatures.Add($"{result} {owner}::Create<System.Byte>(System.ReadOnlySpan`1<!!0>)");
        }
        AddVector64Signatures(signatures);
        return signatures;
    }

    // Portable transfers and conversions use Vector64<ulong>. Only the two AdvSimd calls use Vector64<uint>.
    private static void AddVector64Signatures(HashSet<string> signatures)
    {
        var owner = $"{Intrinsics}.Vector64";
        var open = Vector(64, "!!0");
        foreach (var suffix in new[] { "", ",System.UIntPtr" })
        {
            signatures.Add($"{open} {owner}::LoadUnsafe<System.UInt64>(!!0&{suffix})");
            signatures.Add($"System.Void {owner}::StoreUnsafe<System.UInt64>({open},!!0&{suffix})");
        }
        signatures.Add($"{Vector(128, "!!0")} {owner}::ToVector128Unsafe<System.UInt64>({open})");
        signatures.Add($"{open} {Intrinsics}.Vector128::GetLower<System.UInt64>({Vector(128, "!!0")})");
        signatures.Add($"{V128UInt64} {Intrinsics}.Vector128::Create({V64UInt64},{V64UInt64})");
    }

    private static bool HardwareModel(string signature, FeatureProfile profile)
    {
        if (PortableVectorSignatures.Contains(signature)) return true;
        bool Require(Feature feature)
        {
            if (!profile.Get(feature))
                throw new InvalidDataException($"Reachable intrinsic lacks {feature}: {signature}");
            return true;
        }
        if (signature == $"{V256UInt64} {Avx2}::And({V256UInt64},{V256UInt64})")
            return Require(Feature.Avx2);
        if (signature == $"{V256UInt64} {Avx2}::Or({V256UInt64},{V256UInt64})")
            return Require(Feature.Avx2);
        if (signature == $"{V256UInt64} {Avx2}::Xor({V256UInt64},{V256UInt64})")
            return Require(Feature.Avx2);
        if (signature == $"{V256UInt64} {Avx2}::AndNot({V256UInt64},{V256UInt64})")
            return Require(Feature.Avx2);
        if (signature == $"{V256UInt64} {Avx2}::ShiftLeftLogical({V256UInt64},{V128UInt64})")
            return Require(Feature.Avx2);
        if (signature == $"{V256UInt64} {Avx2}::ShiftRightLogical({V256UInt64},{V128UInt64})")
            return Require(Feature.Avx2);
        if (signature == $"{V512UInt64} {X86}.Avx512F::CompareLessThan({V512UInt64},{V512UInt64})")
            return Require(Feature.Avx512F);
        if (signature == $"{V512UInt64} {X86}.Avx512F::CompareGreaterThan({V512UInt64},{V512UInt64})")
            return Require(Feature.Avx512F);
        if (signature == $"System.Int32 {Avx512DQ}::MoveMask({V512UInt64})")
            return Require(Feature.Avx512DQ);
        foreach (int width in new[] { 128, 256 })
        {
            string ulongVector = Vector(width, "System.UInt64");
            string genericVector = Vector(width, "!!0");
            string memberVector = Vector(width, "!0");
            string owner = $"System.Runtime.Intrinsics.Vector{width}";
            string genericOwner = Vector(width, "System.UInt64");
            foreach (var name in new[] { "op_Addition", "op_Subtraction", "op_Multiply" })
                if (signature == $"{memberVector} {genericOwner}::{name}({memberVector},{memberVector})")
                    return true;
            if (signature == $"{genericVector} {owner}::LessThan<System.UInt64>({genericVector},{genericVector})")
            {
                return true;
            }
            if (signature == $"{genericVector} {owner}::LessThan<System.Int64>({genericVector},{genericVector})")
                return true;
            foreach ((string method, string target) in new[] { ("AsByte", "System.Byte"), ("AsUInt32", "System.UInt32"),
                ("AsInt64", "System.Int64"), ("AsDouble", "System.Double"), ("AsUInt64", "System.UInt64"),
                ("AsInt32", "System.Int32"), ("AsSingle", "System.Single") })
                foreach (string source in new[]
                {
                    "System.UInt64", "System.Byte", "System.UInt32", "System.Int64", "System.Int32", "System.Single"
                })
                    if (signature == $"{Vector(width, target)} {owner}::{method}<{source}>({genericVector})")
                        return true;
            string longVector = Vector(width, "System.Int64");
            if (signature == $"{longVector} {owner}::ShiftRightArithmetic({longVector},System.Int32)")
                return true;
            if (signature == $"{ulongVector} {owner}::CreateScalar(System.UInt64)")
                return true;
            if (signature == $"{Vector(width, "System.UInt32")} {owner}::CreateScalar(System.UInt32)")
                return true;
            if (signature == $"!!0 {owner}::Sum<System.UInt64>({genericVector})")
                return true;
        }
        return signature switch
        {
            $"{V128UInt64} {Intrinsics}.Arm.AdvSimd::ExtractVector128({V128UInt64},{V128UInt64},System.Byte)" =>
                Require(Feature.AdvSimd),
            $"{V128UInt64} {Intrinsics}.Arm.AdvSimd::ReverseElement8({V128UInt64})" =>
                Require(Feature.AdvSimd),
            $"{V64UInt32} {Intrinsics}.Arm.AdvSimd::ExtractNarrowingLower({V128UInt64})" =>
                Require(Feature.AdvSimd),
            $"{V128UInt64} {Intrinsics}.Arm.AdvSimd::MultiplyWideningLower({V64UInt32},{V64UInt32})" =>
                Require(Feature.AdvSimd),
            $"{V128UInt64} {Intrinsics}.Arm.AdvSimd/Arm64::ZipLow({V128UInt64},{V128UInt64})" =>
                Require(Feature.AdvSimd),
            $"{V128UInt64} {Intrinsics}.Arm.AdvSimd/Arm64::ZipHigh({V128UInt64},{V128UInt64})" =>
                Require(Feature.AdvSimd),
            $"{V128UInt64} {X86}.Sse2::ShiftLeftLogical128BitLane({V128UInt64},System.Byte)" =>
                Require(Feature.Sse2),
            $"{V128UInt64} {X86}.Sse2::Multiply({V128UInt32},{V128UInt32})" =>
                Require(Feature.Sse2),
            $"{V128Byte} {X86}.Ssse3::AlignRight({V128Byte},{V128Byte},System.Byte)" =>
                Require(Feature.Ssse3),
            $"{V128Byte} {X86}.Ssse3::Shuffle({V128Byte},{V128Byte})" =>
                Require(Feature.Ssse3),
            $"{V256Byte} {Avx2}::Shuffle({V256Byte},{V256Byte})" =>
                Require(Feature.Avx2),
            $"{V128Byte} {X86}.Aes::Encrypt({V128Byte},{V128Byte})" => Require(Feature.Aes),
            $"{V128Byte} {Intrinsics}.Arm.Aes::Encrypt({V128Byte},{V128Byte})" =>
                Require(Feature.ArmAes),
            $"{V128Byte} {Intrinsics}.Arm.Aes::MixColumns({V128Byte})" =>
                Require(Feature.ArmAes),
            $"{V128UInt64} {Intrinsics}.Arm.Sha3::Xor({V128UInt64},{V128UInt64},{V128UInt64})" =>
                Require(Feature.ArmSha3),
            $"{V128UInt64} {Intrinsics}.Arm.Sha3::BitwiseClearXor({V128UInt64},{V128UInt64},{V128UInt64})" =>
                Require(Feature.ArmSha3),
            $"{V128UInt64} {Intrinsics}.Arm.Sha3::BitwiseRotateLeftBy1AndXor({V128UInt64},{V128UInt64})" =>
                Require(Feature.ArmSha3),
            $"{V128UInt64} {Intrinsics}.Arm.Sha3::XorRotateRight({V128UInt64},{V128UInt64},System.Byte)" =>
                Require(Feature.ArmSha3),
            $"{V256UInt64} {Avx2}::Permute4x64({V256UInt64},System.Byte)" =>
                Require(Feature.Avx2),
            $"{V256UInt32} {Avx2}::Blend({V256UInt32},{V256UInt32},System.Byte)" =>
                Require(Feature.Avx2),
            $"{V256Int32} {Avx2}::Blend({V256Int32},{V256Int32},System.Byte)" =>
                Require(Feature.Avx2),
            $"{V256UInt64} {Avx2}::Add({V256UInt64},{V256UInt64})" =>
                Require(Feature.Avx2),
            $"{V256UInt64} {Avx2}::CompareEqual({V256UInt64},{V256UInt64})" =>
                Require(Feature.Avx2),
            $"{V256UInt64} {Avx2}::ShiftLeftLogical({V256UInt64},System.Byte)" =>
                Require(Feature.Avx2),
            $"{V256Int64} {Avx2}::CompareGreaterThan({V256Int64},{V256Int64})" =>
                Require(Feature.Avx2),
            $"{V256UInt64} {Avx2}::Multiply({V256UInt32},{V256UInt32})" =>
                Require(Feature.Avx2),
            $"{V256UInt64} {Avx2}::ShiftRightLogical({V256UInt64},System.Byte)" =>
                Require(Feature.Avx2),
            $"{V256UInt64} {Avx512FVL}::AlignRight64({V256UInt64},{V256UInt64},System.Byte)" =>
                Require(Feature.Avx512FVL),
            $"{V256UInt64} {Avx512FVL}::TernaryLogic({V256UInt64},{V256UInt64},{V256UInt64},System.Byte)" =>
                Require(Feature.Avx512FVL),
            $"{V256UInt64} {Avx512FVL}::PermuteVar4x64x2({V256UInt64},{V256UInt64},{V256UInt64})" =>
                Require(Feature.Avx512FVL),
            $"{V256UInt64} {Avx512FVL}::CompareLessThan({V256UInt64},{V256UInt64})" =>
                Require(Feature.Avx512FVL),
            $"{V256UInt64} {Avx512FVL}::CompareGreaterThan({V256UInt64},{V256UInt64})" =>
                Require(Feature.Avx512FVL),
            $"{V256UInt64} {Avx512FVL}::CompareGreaterThanOrEqual({V256UInt64},{V256UInt64})" =>
                Require(Feature.Avx512FVL),
            $"System.Int32 {Avx512DQ}::MoveMask({V256UInt64})" =>
                Require(Feature.Avx512DQ),
            $"{V256UInt64} {Avx512DQ}/VL::MultiplyLow({V256UInt64},{V256UInt64})" =>
                Require(Feature.Avx512DQVL),
            $"System.Int32 {Avx}::MoveMask({V256Double})" => Require(Feature.Avx),
            $"System.Int32 {Avx}::MoveMask({V256Single})" => Require(Feature.Avx),
            $"{V256Single} {Avx}::Blend({V256Single},{V256Single},System.Byte)" =>
                Require(Feature.Avx),
            $"System.Boolean {Avx}::TestZ({V256UInt64},{V256UInt64})" => Require(Feature.Avx),
            $"System.UInt32 {X86}.Bmi1::BitFieldExtract(System.UInt32,System.Byte,System.Byte)" =>
                Require(Feature.Bmi1),
            $"System.UInt64 {X86}.Bmi2/X64::MultiplyNoFlags(System.UInt64,System.UInt64)" =>
                Require(Feature.Bmi2),
            $"System.UInt64 {Intrinsics}.Arm.ArmBase/Arm64::MultiplyHigh(System.UInt64,System.UInt64)" =>
                Require(Feature.ArmBase64),
            X86DivRemSignature => Require(Feature.X86Base64),
            _ => false
        };
    }
}
