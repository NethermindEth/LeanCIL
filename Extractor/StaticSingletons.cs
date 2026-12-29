using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

internal static partial class StaticValues
{
    /// <summary>A direct return of the owner's static slot with exactly its declared closed class type.</summary>
    /// <remarks>Specialization clears a clone's generic parameters, so the original definition is checked.</remarks>
    internal static bool SingletonGetter(MethodDefinition method) =>
        method.IsStatic && !method.HasParameters && !MethodSpecialization.Definition(method).HasGenericParameters &&
        !method.DeclaringType.HasGenericParameters && ObjectTypes.GenericCandidate(method.ReturnType) &&
        !method.Body.HasVariables && !method.Body.HasExceptionHandlers &&
        method.Body.Instructions is
            [{ OpCode.Code: Code.Ldsfld, Operand: FieldReference loaded }, { OpCode.Code: Code.Ret }] &&
        loaded.DeclaringType.Scope == method.Module && loaded.DeclaringType.Resolve() == method.DeclaringType &&
        SameType(loaded.FieldType, method.ReturnType);

    static bool SameType(TypeReference left, TypeReference right) =>
        StructuralSignatures.Current.Type(left).Equals(StructuralSignatures.Current.Type(right));

    static void ValidateSingleton(FieldDefinition field, FieldReference loaded, string architecture)
    {
        var type = field.FieldType;
        if (type is not GenericInstanceType { GenericArguments: [{ IsValueType: true } argument] } ||
            argument is TypeSpecification or GenericParameter || argument.Scope != field.Module ||
            argument.Resolve() is not { IsValueType: true, HasGenericParameters: false, IsEnum: false } ||
            type.Scope != field.Module || !SameType(type, loaded.FieldType) || !PrivateClassSlot(field))
        {
            throw Unsupported(field, "Expected a private singleton closed over one local value type.");
        }
        ObjectTypes.ValidateGeneric(type);
        RuntimeModels.ValidateTypeIdentity(argument, field.Module, architecture);
        MetadataValidation.ByValue(argument, field.Module, architecture);
    }

    // The emitter states an admitted class as an object owner, the only owner Lean gives a singleton slot.
    static bool PrivateClassSlot(FieldDefinition field) =>
        field.IsPrivate && !field.HasConstant && ObjectTypes.Is(field.DeclaringType);

    // Both the reference and its identity are observable. Require a fresh object even with --assume-initialized.
    static Value Singleton(FieldDefinition field, Context context, IList<Instruction> code, int store)
    {
        if (!StaticInitializers.Unobservable(field.DeclaringType) || store == 0 ||
            code[store - 1] is not { OpCode.Code: Code.Newobj, Operand: MethodReference created } ||
            code[store].Operand is not FieldReference stored ||
            !SameType(created.DeclaringType, field.FieldType) || !SameType(stored.FieldType, field.FieldType))
        {
            throw Unsupported(field, "Expected a direct store of a fresh instance of the exact fieldless class.");
        }
        if (context.SlotAddress(field) is { } user)
        {
            throw Unsupported(field, $"Its slot address is taken in {user.FullName}.");
        }
        if (UnsafeAccessor(field.Module) is { } accessor)
        {
            throw Unsupported(field, $"Its module declares an [UnsafeAccessor] method, {accessor.FullName}.");
        }
        return new(field, null, [], new byte[ObjectTypes.FieldSlot], Opaque: true);
    }
}
