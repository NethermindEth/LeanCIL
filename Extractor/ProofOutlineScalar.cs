using ILOpCode = System.Reflection.Metadata.ILOpCode;
using System.Globalization;
using System.Text.RegularExpressions;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// Straight-line bodies over word arguments that branch on tests of their words or fault on checked arithmetic.
internal static partial class ProofOutline
{
    /// <summary>The most return paths a scalar outline splits a body into.</summary>
    const int MaxScalarPaths = 8;

    /// <summary>The arithmetic lemma, expression and signedness for a checked CIL opcode.</summary>
    static (string Name, string Symbol, bool Signed)? CheckedWord(Code opcode) => opcode switch
    {
        Code.Add_Ovf => ("add", "+", true),
        Code.Add_Ovf_Un => ("add", "+", false),
        Code.Sub_Ovf => ("sub", "-", true),
        Code.Sub_Ovf_Un => ("sub", "-", false),
        Code.Mul_Ovf => ("mul", "*", true),
        Code.Mul_Ovf_Un => ("mul", "*", false),
        _ => null
    };

    /// <summary>What a scalar body does from one pc to a return along every path.</summary>
    abstract record ScalarStep;

    /// <summary>A return, stepped with the facts of the path that reaches it.</summary>
    sealed record ScalarReturn : ScalarStep;

    /// <summary>An overflow-checked operation: the body continues where `Fits` holds and throws where it fails,
    /// a side the precondition must rule out; `Lemma` steps it given `Fits`.</summary>
    sealed record ScalarCheck(string Fits, string Lemma, string Operation, int Pc, string[] SignedLiterals,
        ScalarStep Next) : ScalarStep;

    /// <summary>A conditional branch on `Condition` of named words, with the pc and steps of each side.</summary>
    sealed record ScalarSplit(string Condition, int Pc, int HoldsPc, ScalarStep Holds, int FailsPc,
        ScalarStep Fails) : ScalarStep;

    /// <summary>A word on the walked stack: its term, or null when the outline does not name it.</summary>
    sealed record ScalarWord(string? Term, int Bits, (int Width, long Value, bool Numeral)? Constant = null)
    {
        internal long? NumeralValue => Constant is { Numeral: true } literal ? literal.Value : null;

        // Overflow bounds project toNat or toInt directly from a literal, with no other operand to fix its width.
        internal string? CheckedOperand => StructLiteral(Constant)?.Term ?? (Term is null ? null : Operand(Term));

        internal string? SignedLiteral => Constant is { } literal
            ? $"show {CheckedOperand}.toInt = {LeanText.Integer(literal.Value)} by decide"
            : null;
    }

    /// <summary>Only bare numerals can appear without parentheses as scalar operands.</summary>
    static string ScalarLiteral((int Width, long Value, bool Numeral) constant)
    {
        var text = LeanText.Integer(constant.Value);
        return constant.Numeral ? text : $"({text})";
    }

    /// <summary>The paths of a body over word arguments that tests named words or checks arithmetic, with no
    /// backward jump; null when it does neither, has another operation or splits into too many paths.</summary>
    static ScalarStep? ScalarPaths(Specification spec, Method emitted)
    {
        var outline = emitted;
        var plainReturn = LeanEmitter.Narrow(spec.Method.ReturnType) is null;
        if (spec.Parameters.Any(parameter => parameter.Shape != ParameterShape.Scalar)) return null;
        var paths = 0;
        var decided = false;
        ScalarStep? Walk(int pc, ImmutableStack stack)
        {
            for (; pc < outline.InstructionCount; pc++)
            {
                var op = outline.StackCodeAt(pc);
                if (emitted.ArgumentAt(pc) is int argument && MethodArguments.Plain(spec.Method, argument))
                {
                    var parameter = spec.Parameters[argument];
                    stack = stack.Push(new(parameter.Name, 8 * parameter.Width));
                }
                else if (emitted.ConstantAt(pc) is { Width: 32 or 64 } constant)
                    stack = stack.Push(new(ScalarLiteral(constant), constant.Width, constant));
                else if (ArithmeticSymbol(op) is { } arithmeticSymbol)
                {
                    if (stack.Count < 2) return null;
                    stack = stack.Pop(out var right).Pop(out var left);
                    stack = stack.Push(new(left.Term is null || right.Term is null ? null
                        : $"{Operand(left.Term)} {arithmeticSymbol} {Operand(right.Term)}", right.Bits));
                }
                else if (op is Code stackOp && CheckedWord(stackOp) is { } checkedWord)
                {
                    if (stack.Count < 2) return null;
                    stack = stack.Pop(out var right).Pop(out var left);
                    if (left.Bits != right.Bits || left.CheckedOperand is not { } first ||
                        right.CheckedOperand is not { } second) return null;
                    var (operation, symbol, signed) = checkedWord;
                    var fits = Fits(operation, signed, first, second, symbol, left.Bits);
                    stack = stack.Push(new(left.Term is null || right.Term is null ? null
                        : $"{Operand(left.Term)} {symbol} {Operand(right.Term)}", left.Bits));
                    decided = true;
                    if (Walk(pc + 1, stack) is not { } next) return null;
                    var reading = signed ? "signed" : "unsigned";
                    string[] literals = signed
                        ? [.. new[] { left.SignedLiteral, right.SignedLiteral }.OfType<string>().Distinct()]
                        : [];
                    return new ScalarCheck(fits, $"CIL.checkedValues_{operation}_{reading}_i{left.Bits}",
                        operation, pc, literals, next);
                }
                else if (emitted.BranchAt(pc) is { } jump)
                {
                    var target = jump.Target;
                    if (target <= pc) return null;
                    if (jump.Kind == ILOpCode.Br) { pc = target - 1; continue; }
                    var operands = new ScalarWord[Body.BranchOperands(jump.Kind)];
                    if (stack.Count < operands.Length) return null;
                    for (var position = operands.Length - 1; position >= 0; position--)
                        stack = stack.Pop(out operands[position]);
                    if (operands.Any(operand => operand.Term is null || operand.Bits != operands[0].Bits))
                        return null;
                    // A test of literals is decided here; a split on it leaves an infeasible side no step closes.
                    if (operands.All(operand => operand.NumeralValue is not null))
                    {
                        decided = true;
                        long[] literals = [.. operands.Select(operand => operand.NumeralValue!.Value)];
                        if (Taken(jump.Kind, literals, operands[0].Bits)) pc = target - 1;
                        continue;
                    }
                    var (condition, takenWhenTrue) = Body.Test(jump.Kind, [.. operands.Select(operand =>
                        new Body.Operand(Operand(operand.Term!), operand.NumeralValue))], operands[0].Bits);
                    var (holds, fails) = takenWhenTrue ? (target, pc + 1) : (pc + 1, target);
                    decided = true;
                    if (Walk(holds, stack) is not { } holdsStep || Walk(fails, stack) is not { } failsStep)
                        return null;
                    return new ScalarSplit(condition, pc, holds, holdsStep, fails, failsStep);
                }
                else if (op is Code.Ret && plainReturn)
                    return ++paths > MaxScalarPaths ? null : new ScalarReturn();
                else if (op == Code.Nop) { }
                else if (emitted.PureAt(pc, plainReturn))
                {
                    if (stack.Count == 0) return null;
                    stack = stack.Pop(out var word);
                    // A widened literal can supply an overflow bound. Other conversions remain unnamed.
                    if (op is Code.Conv_I8 or Code.Conv_U8 && word.Constant is { Width: 32 } input)
                    {
                        long value = op == Code.Conv_I8 ? (int)input.Value : (uint)input.Value;
                        stack = stack.Push(new(null, 64, (64, value, false)));
                        continue;
                    }
                    stack = stack.Push(new(null,
                        op is Code.Conv_U8 or Code.Conv_I8 or Code.Conv_I
                            ? 64
                        : op is Code.Conv_U4 or Code.Conv_I4 ||
                            emitted.BitCountWidthAt(pc) == 32 ? 32
                        : word.Bits));
                }
                else return null;
            }
            return null;
        }
        var walked = Walk(0, ImmutableStack.Empty);
        return decided ? walked : null;
    }

    /// <summary>Whether a conditional branch of `kind` on literal operands, read at `bits` bits, is taken.
    /// </summary>
    static bool Taken(ILOpCode kind, long[] values, int bits)
    {
        ulong Word(int index) => bits == 32 ? (uint)values[index] : (ulong)values[index];
        long Signed(int index) => bits == 32 ? (int)values[index] : values[index];
        return kind switch
        {
            ILOpCode.Brfalse => Word(0) == 0,
            ILOpCode.Brtrue => Word(0) != 0,
            ILOpCode.Beq => Word(0) == Word(1),
            ILOpCode.Bne_un => Word(0) != Word(1),
            ILOpCode.Blt => Signed(0) < Signed(1),
            ILOpCode.Ble => Signed(0) <= Signed(1),
            ILOpCode.Bgt => Signed(0) > Signed(1),
            ILOpCode.Bge => Signed(0) >= Signed(1),
            ILOpCode.Blt_un => Word(0) < Word(1),
            ILOpCode.Ble_un => Word(0) <= Word(1),
            ILOpCode.Bgt_un => Word(0) > Word(1),
            ILOpCode.Bge_un => Word(0) >= Word(1),
            _ => throw new ArgumentException($"`{kind}` is not a conditional branch", nameof(kind))
        };
    }

    [GeneratedRegex(@"\A[\w.]+\z")]
    private static partial Regex AtomicOperand { get; }

    static string Operand(string term) => AtomicOperand.IsMatch(term) ? term : $"({term})";

    /// <summary>The fact under which a checked operation of `bits`-bit words does not overflow.</summary>
    static string Fits(string operation, bool signed, string left, string right, string symbol, int bits)
    {
        if (signed)
        {
            var value = $"{left}.toInt {symbol} {right}.toInt";
            return $"-2 ^ {bits - 1} ≤ {value} ∧ {value} < 2 ^ {bits - 1}";
        }
        var (a, b) = ($"{left}.toNat", $"{right}.toNat");
        return operation == "sub" ? $"{b} ≤ {a}" : $"{a} {symbol} {b} < 2 ^ {bits}";
    }

    /// <summary>The proof of a scalar body's paths: a `by_cases` at each test and each checked operation, and at
    /// every return the run stepped with the path's facts and its own postcondition.</summary>
    static void ScalarRun(Writer lean, Specification spec, ScalarStep root)
    {
        var returns = 0;
        var checks = 0;
        var splits = 0;
        var many = Returns(root) > 1;
        void Emit(ScalarStep step, string indent, IReadOnlyList<string> facts, string where)
        {
            switch (step)
            {
                case ScalarReturn:
                    var suffix = many ? (++returns).ToString(CultureInfo.InvariantCulture) : "";
                    lean.Line($"{indent}refine ⟨CIL.executionBound Extracted.program 0, ?final{suffix}, " +
                        $"?results{suffix}, ?run, ?postcondition⟩");
                    lean.Line($"{indent}case run => cil_checked_steps [{string.Join(", ", facts)}]");
                    spec.Postcondition(lean, indent, "Postcondition of the returned value" + where);
                    break;
                case ScalarCheck check:
                    var index = ++checks;
                    var location = Location(spec.Method, check.Pc);
                    lean.Line($"{indent}by_cases fits{index} : {check.Fits}");
                    lean.Noted(indent, "·", $"the checked {check.Operation} at {location} fits");
                    // A fact at the stepped instruction's level; the step reduces with it where the bounds recurse.
                    lean.Line($"{indent}  have checked{index} := {check.Lemma} fits{index}");
                    Emit(check.Next, indent + "  ", [.. facts, $"checked{index}"], where);
                    lean.Noted(indent, "·", $"it overflows and throws at {location}, which Precondition must rule out");
                    lean.Line($"{indent}  exfalso");
                    // The precondition can state the signed bound with an ordinary integer literal.
                    foreach (var literal in check.SignedLiterals)
                        lean.Line($"{indent}  rw [{literal}] at fits{index}");
                    lean.Line($"{indent}  cil_loop_obligation [Precondition]");
                    break;
                case ScalarSplit split:
                    var branch = $"branch{++splits}";
                    lean.Line($"{indent}by_cases {branch} : {split.Condition}");
                    lean.Noted(indent, "·", $"`{branch}` holds: continues at {Location(spec.Method, split.HoldsPc)}");
                    Emit(split.Holds, indent + "  ", [.. facts, branch], Joined(where, $"`{branch}` holds"));
                    lean.Noted(indent, "·", $"`{branch}` fails: continues at {Location(spec.Method, split.FailsPc)}");
                    Emit(split.Fails, indent + "  ", [.. facts, branch], Joined(where, $"`{branch}` fails"));
                    break;
            }
        }
        Emit(root, "  ", [], "");
    }

    static string Joined(string where, string side) => where.Length == 0 ? " where " + side : $"{where} and {side}";

    static int Returns(ScalarStep step) => step switch
    {
        ScalarCheck check => Returns(check.Next),
        ScalarSplit split => Returns(split.Holds) + Returns(split.Fails),
        _ => 1
    };

    /// <summary>A persistent stack, so each side of a split walks on from the same values.</summary>
    sealed class ImmutableStack
    {
        internal static readonly ImmutableStack Empty = new(null, null!, 0);
        readonly ImmutableStack? below;
        readonly ScalarWord top;

        ImmutableStack(ImmutableStack? below, ScalarWord top, int count) =>
            (this.below, this.top, Count) = (below, top, count);

        internal int Count { get; }

        internal ImmutableStack Push(ScalarWord word) => new(this, word, Count + 1);

        internal ImmutableStack Pop(out ScalarWord word)
        {
            word = top;
            return below!;
        }
    }
}
