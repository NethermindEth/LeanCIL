using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

/// <summary>
/// Static constructors that no extracted method can observe, whose owners therefore need no initialization assumption.
/// </summary>
/// <remarks>
/// Such a constructor only stores fresh instances of field-less classes into static readonly fields of its own type.
/// A load of any static field of the owner still needs the initialization assumption.
/// Without one, the stored references are never observed.
/// Creating each instance runs only <c>System.Object::.ctor()</c>, which has no effect.
/// It starts no other type's initializer: the class has none unless it is the owner, whose initializer is running.
/// Whenever the runtime runs the constructor, it changes nothing a proof can see.
/// Only allocation and stack exhaustion could make it fail, and the deployment provides both resources.
/// </remarks>
internal static class StaticInitializers
{
    /// <summary>
    /// Whether the static constructor of <paramref name="owner"/> is <c>newobj C::.ctor(); stsfld F</c> pairs and a
    /// <c>ret</c>.
    /// Each pair must create an unobservable instance and store it into a static readonly field of the owner.
    /// </summary>
    internal static bool Unobservable(TypeDefinition owner)
    {
        if (owner.Methods.Where(method => method.IsConstructor && method.IsStatic).ToArray() is not
            [{ HasBody: true, Parameters.Count: 0 } constructor] ||
            constructor.Body.HasVariables || constructor.Body.HasExceptionHandlers)
        {
            return false;
        }
        var code = constructor.Body.Instructions;
        if (code.Count % 2 != 1 || code[^1].OpCode.Code != Code.Ret)
        {
            return false;
        }
        for (var index = 0; index + 1 < code.Count; index += 2)
        {
            if (code[index] is not { OpCode.Code: Code.Newobj, Operand: MethodReference created } ||
                code[index + 1] is not { OpCode.Code: Code.Stsfld, Operand: FieldReference stored } ||
                !FreshInstance(owner, created) || !OwnField(owner, stored))
            {
                return false;
            }
        }
        return true;
    }

    // Creating an instance is unobservable for a concrete class of the owner's module that derives from System.Object.
    // It must have no instance fields, no finalizer and no initializer of its own.
    // Its parameterless constructor must only call System.Object's.
    static bool FreshInstance(TypeDefinition owner, MethodReference created)
    {
        if (created is not { Name: ".ctor", HasThis: true, ExplicitThis: false, Parameters.Count: 0 } ||
            created is GenericInstanceMethod || created.ReturnType.MetadataType != MetadataType.Void ||
            created.Resolve() is not { HasBody: true } constructor || constructor.DeclaringType is not { } type ||
            type.Module != owner.Module || constructor.Body.HasVariables || constructor.Body.HasExceptionHandlers)
        {
            return false;
        }
        var fieldless = type is { IsValueType: false, IsInterface: false, IsAbstract: false } &&
            type.BaseType is { FullName: "System.Object" } parent &&
            RuntimeModels.ExactScope(parent, PlatformAssemblies.SystemRuntime) &&
            type.Fields.All(field => field.IsStatic) &&
            !type.Methods.Any(method => method is { Name: "Finalize", IsVirtual: true, Parameters.Count: 0 }) &&
            (type == owner || !type.Methods.Any(method => method.IsConstructor && method.IsStatic));
        return fieldless && constructor.Body.Instructions is
            [{ OpCode.Code: Code.Ldarg_0 }, { OpCode.Code: Code.Call, Operand: MethodReference objectConstructor },
                { OpCode.Code: Code.Ret }] &&
            RuntimeModels.ObjectConstructor(objectConstructor);
    }

    // A static readonly field the owner declares, named through the owner or its instantiation at its own parameters.
    // The store therefore starts no other initializer.
    static bool OwnField(TypeDefinition owner, FieldReference stored)
    {
        var ownStorage = stored.DeclaringType switch
        {
            GenericInstanceType instance => instance.ElementType.Resolve() == owner &&
                instance.GenericArguments.Count == owner.GenericParameters.Count &&
                instance.GenericArguments.Select((argument, position) =>
                    argument is GenericParameter { Type: GenericParameterType.Type } parameter &&
                    parameter.Position == position).All(same => same),
            TypeSpecification => false,
            var plain => !owner.HasGenericParameters && plain.Resolve() == owner,
        };
        return ownStorage && stored.Resolve() is { IsStatic: true, IsInitOnly: true, HasConstant: false } field &&
            field.DeclaringType == owner && (field.Attributes & FieldAttributes.HasFieldRVA) == 0;
    }
}
