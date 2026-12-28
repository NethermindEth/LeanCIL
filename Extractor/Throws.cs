using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// Folds recognized exception constructors into named faults. This mirrors
// CIL.Extraction.foldRoles; Lean rechecks every raised type. The constructor is not run.
internal static class Throws
{
    const int ArgumentLimit = 4;
    /// <summary>
    /// The folded raises, the operands and interiors they elide, and the parameter-name loads they keep live.
    /// A clause protecting a candidate's throw leaves it unfolded, since a folded raise carries no object to catch.
    /// </summary>
    internal sealed record Analysis(
        Dictionary<Instruction, ExceptionType> Raises, HashSet<Instruction> Operands, HashSet<Instruction> Interior,
        HashSet<Instruction> ParameterNames, HashSet<Instruction> Protected);

    /// <summary>A live construction replaced by a named fault, at the IL offset of its newobj.</summary>
    internal sealed record Folded(string Method, int Offset, string Constructor, bool AlwaysReadsResource);

    /// <summary>Collect live folds after selecting the constructors that run from the bound image.</summary>
    internal static void CollectFoldedSites(MethodDefinition method, IReadOnlySet<Instruction> reachable,
        IReadOnlySet<Instruction>? bound, List<Folded> sites)
    {
        foreach (var (site, owner) in Analyze(method, bound).Raises)
        {
            if (!reachable.Contains(site)) continue;
            var creation = site.Previous;
            var constructor = (MethodReference)creation.Operand;
            // In the admitted .NET 11 overloads, a single string on these two types is a parameter name.
            var alwaysReadsResource = constructor.Parameters.Count switch
            {
                0 => owner != ExceptionType.BaseException,
                1 => owner is ExceptionType.ArgumentNull or ExceptionType.ArgumentOutOfRange,
                _ => false
            };
            sites.Add(new(method.FullName, creation.Offset, constructor.FullName, alwaysReadsResource));
        }
    }

    const string Message = "System.String";
    const string Inner = "System.Exception";
    const string Actual = "System.Object";

    // Keep the same parameter lists in CIL.Extraction.admittedParameters.
    static string[][] AdmittedParameters(ExceptionType exception) => exception switch
    {
        ExceptionType.BaseException or ExceptionType.InvalidOperation => [[], [Message], [Message, Inner]],
        ExceptionType.SystemException or ExceptionType.ApplicationException or ExceptionType.Arithmetic or
            ExceptionType.DivideByZero or ExceptionType.Overflow or ExceptionType.NotSupported or
            ExceptionType.NotImplemented or ExceptionType.IndexOutOfRange or ExceptionType.NullReference or
            ExceptionType.Format => [[], [Message]],
        ExceptionType.Argument =>
            [[], [Message], [Message, Message], [Message, Inner], [Message, Message, Inner]],
        ExceptionType.ArgumentNull => [[], [Message], [Message, Message]],
        ExceptionType.ArgumentOutOfRange =>
            [[], [Message], [Message, Message], [Message, Inner], [Message, Actual, Message]],
        ExceptionType.InvalidCast or ExceptionType.ArrayTypeMismatch or ExceptionType.OutOfMemory => [],
        _ => throw new ArgumentOutOfRangeException(nameof(exception))
    };

    /// <summary>The member whose runtime type <paramref name="type"/> names, or null for any other type.</summary>
    internal static ExceptionType? Owner(TypeReference type)
    {
        if (type is TypeSpecification || type.IsNested || type.Namespace != "System" ||
            LayoutEvidence.Scope(type) != TypeTests.RuntimeScope) return null;
        foreach (ExceptionType exception in ExceptionTypeText.All)
            if (type.Name == exception.MetadataName()) return exception;
        return null;
    }

    static bool AdmittedConstructor(MethodReference constructor, ExceptionType exception)
    {
        var parameters = constructor.Parameters.Select(parameter => parameter.ParameterType).ToArray();
        if (parameters.Any(parameter => parameter is TypeSpecification ||
            LayoutEvidence.Scope(parameter) != TypeTests.RuntimeScope)) return false;
        var names = parameters.Select(parameter => parameter.FullName).ToArray();
        return AdmittedParameters(exception).Any(admitted => admitted.SequenceEqual(names, StringComparer.Ordinal));
    }

    static ExceptionType? Raised(Instruction instruction, IList<Instruction> code, int start, int count) =>
        instruction.OpCode.Code == Code.Newobj && instruction.Operand is MethodReference constructor &&
        constructor is not GenericInstanceMethod && constructor.Name == ".ctor" && constructor.HasThis &&
        !constructor.ExplicitThis && constructor.CallingConvention == MethodCallingConvention.Default && !constructor.HasGenericParameters &&
        constructor.ReturnType.MetadataType == MetadataType.Void && constructor.Parameters.Count == count &&
        constructor.Parameters.Select((parameter, index) =>
            parameter.ParameterType.MetadataType == MetadataType.String ||
            code[start + index].OpCode.Code == Code.Ldnull).All(valid => valid) &&
        constructor.DeclaringType is not TypeSpecification && !constructor.DeclaringType.IsValueType &&
        Owner(constructor.DeclaringType) is ExceptionType owner && AdmittedConstructor(constructor, owner)
            ? owner : null;

    static readonly System.Runtime.CompilerServices.ConditionalWeakTable<MethodDefinition, Analysis> cache = new();

    /// <summary>The refusal of an instruction of a recognized throw that a clause protects.</summary>
    internal static InvalidDataException ProtectedRefusal(Instruction site) => new($"""
        Unsupported throw inside a protected range: {site}
          A recognized exception constructor is folded into a fault without an object, which no catch can test.
        """.ReplaceLineEndings("\n"));

    /// <summary>
    /// The folds of <paramref name="method"/>, except those whose constructor is one of <paramref name="bound"/>:
    /// a bound construction runs the CoreLib constructor and throws the object it builds.
    /// </summary>
    internal static Analysis Analyze(MethodDefinition method, IReadOnlySet<Instruction>? bound = null) =>
        bound is null || bound.Count == 0 ? cache.GetValue(method, method => Compute(method, null))
            : Compute(method, bound);

    static bool StringArgument(MethodDefinition method, Instruction load)
    {
        var index = load.OpCode.Code switch
        {
            Code.Ldarg_0 => 0,
            Code.Ldarg_1 => 1,
            Code.Ldarg_2 => 2,
            Code.Ldarg_3 => 3,
            Code.Ldarg or Code.Ldarg_S when load.Operand is ParameterDefinition parameter =>
                MethodArguments.Index(method, parameter),
            _ => -1
        };
        index -= method.HasThis ? 1 : 0;
        if (index < 0 || index >= method.Parameters.Count)
        {
            return false;
        }
        var type = method.Parameters[index].ParameterType;
        return type is not TypeSpecification && type.MetadataType == MetadataType.String &&
            LayoutEvidence.Scope(type) == TypeTests.RuntimeScope;
    }

    static (Instruction Name, ExceptionType Owner)? NamedThrow(MethodDefinition method, int start)
    {
        var code = method.Body.Instructions;
        if (start + 3 >= code.Count || code[start + 3].OpCode.Code != Code.Throw ||
            code[start + 2].OpCode.Code != Code.Newobj)
        {
            return null;
        }
        var first = code[start];
        var second = code[start + 1];
        if (first.OpCode.Code == Code.Ldstr && StringArgument(method, second))
        {
            return (second, ExceptionType.Argument);
        }
        if (second.OpCode.Code == Code.Ldstr && StringArgument(method, first))
        {
            return (first, ExceptionType.ArgumentOutOfRange);
        }
        return null;
    }

    static Analysis Compute(MethodDefinition method, IReadOnlySet<Instruction>? bound)
    {
        var code = method.Body.Instructions;
        var analysis = new Analysis([], [], [], [], []);
        var clauses = ExceptionClauses.Of(method);
        var messages = Interpolations.Analyze(method).Results;
        for (var at = 0; at < code.Count; at++)
        {
            var interpolated = messages.Contains(code[at]);
            var named = NamedThrow(method, at);
            var count = named.HasValue ? 2 : interpolated ? 1 : 0;
            while (named is null && !interpolated && count < ArgumentLimit && at + count < code.Count &&
                code[at + count].OpCode.Code is Code.Ldstr or Code.Ldnull)
            {
                count++;
            }
            var raise = at + count + 1;
            if (count == ArgumentLimit || raise >= code.Count || code[raise].OpCode.Code != Code.Throw ||
                Raised(code[at + count], code, at, count) is not ExceptionType raised ||
                (interpolated && raised != ExceptionType.Argument) ||
                (named is { } candidate && candidate.Owner != raised) ||
                bound?.Contains(code[at + count]) == true)
            {
                continue;
            }
            if (clauses.Any(clause => clause.TryStart <= raise && raise < clause.TryEnd))
            {
                for (var k = at; k <= raise; k++)
                {
                    analysis.Protected.Add(code[k]);
                }
                at = raise;
                continue;
            }
            // ToStringAndClear still produces the message. Only the constructor is elided here.
            for (var k = interpolated ? at + 1 : at; k < raise; k++)
            {
                if (code[k] == named?.Name)
                {
                    analysis.ParameterNames.Add(code[k]);
                }
                else
                {
                    analysis.Operands.Add(code[k]);
                }
            }
            for (var k = at + 1; k <= raise; k++)
            {
                analysis.Interior.Add(code[k]);
            }
            analysis.Raises.Add(code[raise], raised);
            at = raise;
        }
        return analysis;
    }
}
