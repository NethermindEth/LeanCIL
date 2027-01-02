# Binding and transporting compiled proofs

This page describes how to bind a proof to an extraction and keep the proof bound when the
extraction changes. It covers the `bind_*` commands that name entries, cutpoints, methods, call
sites and loops, `cil_body` and `cil_embed` for body equalities, and the transports across dead
code, dead locals and hardware profiles. Read this page when a proof names a method index, a pc
or a frame layout, or must hold for several extractions of one method.

## Generate loop entry and cutpoint scaffolding

`bind_entry` is re-exported by `import CIL`. Import `CIL.Safety.LoopScaffold` as well for
`bind_cutpoint` and loop frame stepping to derive a concrete checked entry and a uniquely
identified instruction from an extracted method:

```lean extracted
bind_entry entry := Extracted.method0 with [] from CIL.Safety.Memory.empty
bind_cutpoint cutpoint := Extracted.method0 matching (· matches .brtrue _) with entry.frame
```

`entry.frame`, `entry.memory` and `entry.home0` (and subsequent numeric homes) come from
`enterFrame`, and `entry.checked` proves the allocator returned exactly that frame and memory.
Inputs must reduce to successful allocation, or the command must receive a proof of success; an
invalid entry is rejected.

For reducible span, reference and object slots, `entry.slotN` names the exact initial slot, and
`entry.loadN` and `entry.storeN` specialize shared home lemmas to its storage kind. Span facts
require a valid view with the exact element width and writable mode; store facts accept a
replacement view and preserve memory. Reference and object facts require the replacement
reference to form, null included for an object. These facts do not make an uninitialized slot
readable or grant backing-memory authority.

Binders parameterize the generated declarations, including memory stores for symbolic arguments:

```lean
import CIL.Safety.LoopScaffold

/-- Returns its 32-bit argument. -/
def body : CIL.Method := { code := [.ldarg 0, .ret], locals := [], returnsValue := true }

bind_entry entry (value : CIL.W32) := body
  with [.scalar (.i32 value)] from CIL.Safety.Memory.empty
```

For symbolic initial memory or reference and span arguments, append `using success`, where
`success` proves `(enterFrame body args memory).toOption.isSome = true`; `enterFrame_isSome`
supplies it from `Memory.WellFormed`, `ValuesValid` and `FrameSetupFits` premises. The generated
frame and memory are exact projections of that checked allocation, with no default state or
unchecked adapter. Numeric `homeN` declarations and typed slot and home facts require the frame's
local list to reduce; this form leaves that layout opaque. The command does not infer allocation
premises or generate invariant-preservation verification conditions.

When the success premises are available as rewrite facts, use `simplifying [facts]` instead of
`using`. This form derives an explicit frame and memory expression and checks the resulting entry
equation, allowing stepping to inspect the local slots:

```lean excerpt Examples/Proofs/SpanDrain.lean
bind_entry entry (memory : Memory) (view : SpanView)
    (valid : view.validate memory = .ok ()) (width : view.width = 4)
    (readOnly : view.writable = false) := Extracted.method0
  with [.bufferSpan view] from memory
  simplifying [valid, width, readOnly]
```

The facts must suffice to derive a successful entry; unresolved allocation is an error. The entry
comes from the checked allocator with no assumed frame layout, and the kernel checks
`entry.checked` against the generated definitions. The normalized `entry.frame` takes only the
binders its layout mentions, here `entry.frame memory view`, while `entry.memory`, `entry.result`
and `entry.checked` take them all. For an applied body such as `(body width mode)`, include its
defining name in `simplifying [body, facts]`.

The [span loop](../Examples/Proofs/SpanDrain.lean) proves method invocation, repeated slicing and
parameter reassignment, termination and exact caller memory preservation for any valid readonly
integer span, empty spans included. It requires no read authority or initialization because the
method only observes length and constructs subviews. Its stepping uses generated home facts and
`cil_checked`, the shared simplification set for successful checked values and typed home
operations, which preserves unresolved validity checks and does not unfold instruction
dispatchers. Buffer-span length, indexing and slicing have direct step equations retaining their
memory, bounds and capability checks.

A method whose numeric locals allocate homes in symbolic memory adds `allocating wellFormed`,
where `wellFormed` proves `memory.WellFormed`; `simplifying [facts]` stays optional. Because
`enterFrame` allocates opaque local homes, a bare `invoke` over symbolic memory leaves the frame
abstract and stops at `ldloca`; operator and helper proofs that take local addresses therefore
enter with `bind_entry ... allocating` and `entry.checked` so `ldloca` sees the explicit entry
setup and home references:

```lean excerpt Examples/Proofs/SpanSum.lean
bind_entry entry (memory : Memory) (view : SpanView) (wellFormed : memory.WellFormed)
    (valid : view.validate memory = .ok ()) (width : view.width = 8)
    (readOnly : view.writable = false) := Extracted.method0
  with [.bufferSpan view] from memory allocating wellFormed
  simplifying [valid, width, readOnly]
```

Each home is an opaque reference, so `entry.frame` takes the binders its layout mentions followed by
one `homeN : Reference` per numeric local, here `entry.frame memory view home0`. `entry.checked`
proves there exist homes and an entered memory with their `entry.Checked` evidence, a structure
whose facts a proof selects by field:

- `setup`: `enterFrame` returns exactly that frame and memory;
- `numericN`, one per initialized home:
  [`NumericEntryHome`](../CIL/Safety/NumericLocals.lean) `memory entered kind number home`
  (allocated at or above `memory.nextIdentity` and below `entered.nextIdentity`, holding its
  initializer's bytes, writable); an `.unmodeled` home has `storageN` instead, described under
  [frame facts](PROOFS-BUFFERS.md#carry-frame-facts-through-a-loop);
- `structN`, one per local of a byref-like struct with span fields, zeroed or `.unmodeled`: [`StructEntryHome`](../CIL/Safety/StructHomes.lean) `memory entered memory.nextIdentity size spans zero home` (allocated at or above `memory.nextIdentity` and below `entered.nextIdentity`, at offset zero of the activation's frame storage that reserves each span field, each field's model cells recording its element width and access, every byte readable and writable, and every other byte zero when `zero` holds); its `add`, `typed_field`, `assignable` and `access` give a field's address, the type `ldflda` checks, a view `stfld` accepts, and access to the bytes outside every span field;
- `apartN`, one per struct home when the frame has byte homes: each byte home's allocation differs from the struct home's, as a conjunction in slot order;
- `entryMemory`: [`EntryMemory`](../CIL/Safety/NumericLocals.lean) `memory entered` (caller memory
  kept below its watermark, identities grown, well formed);
- `frame`: for every footprint the entered memory starts a
  [`LoopFrame`](../CIL/Safety/LoopFrames.lean) over the frame's locals, each home remembered as its
  initializer and every other local as `none`.

Four derived theorems are emitted in the `entry.Checked` namespace so proofs read them directly
without rebuilding frame lists:

- `entry.Checked.wellFormed`: `entered.WellFormed`, from `enter.entryMemory`;
- `entry.Checked.staticWorld`: carries `StaticWorldValid descriptors memory` across `enter.setup`
  to `StaticWorldValid descriptors entered` (prefer `enter.staticWorld valid.wellFormed world` over
  applying `enterFrame_preserves_static_world` directly to `enter.setup`, since `enter.setup`
  projects the method's fields);
- `entry.Checked.writableHomes`: `WritableHomes` over the entered frame's locals;
- `entry.Checked.completeHomes`: `CompleteWritableHomes` when every local slot is a byte home.

Open it with `obtain ⟨home0, entered, enter⟩ := entry.checked ...` and read `enter.setup`,
`enter.frame`, `enter.wellFormed`, `enter.staticWorld`, `enter.writableHomes` and the other fields
by name; both the loop tactics and snapshot contract stepping read the fields and derived theorems
of an `entry.Checked` hypothesis directly. `CIL.Safety` provides `makeLocal_reference_null`, so
consumer proofs under `open CIL.Safety` need not define a local lemma of that name. This form
generates no `entry.result`,
`entry.memory` or `homeN` abbreviations, while span, root and object slots still get `slotN`,
`loadN` and `storeN`. `entry.setup` is the setup equation given each home's allocation equation
`madeN` and `kept`. A fact `valid : view.validate memory = .ok ()` is also supplied in the memory
after the homes through [`SpanView.validate_below`](../CIL/Safety/FrameMemoryBelow.lean), so an
assigned span parameter stores without restating its validity. A local that allocates a home
needs a fitting initializer or `.unmodeled`, and a numeric parameter home is rejected.
A struct local with span fields needs its default value or `.unmodeled`, and its slot is skipped by `WritableHomes` and `LocalSnapshots`.
For a parameter with one span field, pass `.holder (prefix, suffix) view`.
The prefix and suffix are lists of `(bits, initialized)` cells covering all ordinary bytes on each side, including padding.
The `allocating` form does not generate a binding for this parameter home. Use `enterFrame` and discharge the `storeHolder` checks in `makeParameterHomes` directly.
A parameter home that allocates nothing (a span, byref, array, method pointer, method table or
object home) and precedes a byte-backed parameter home is reduced first by
`makeParameterHomes_cons_unallocated`, so the later home's `madeN` equation still applies. Its
argument is stored in the memory after the homes allocated before it, so each `validate` or
`form memory r = .ok r` fact is also transported there along the `madeN` equations by
`MemoryBelow.makeLocal_after`.
[SpanSum](../Examples/Proofs/SpanSum.lean), [FillWords](../Examples/Proofs/FillWords.lean),
[Struct](../Examples/Proofs/Struct.lean), [Countdown](../Examples/Proofs/Countdown.lean),
[CountCalls](../Examples/Proofs/CountCalls.lean) and
[CountUntil](../Examples/Proofs/CountUntil.lean) enter this way; Countdown, CountCalls and
CountUntil enter from `Memory.empty` with `Memory.empty_wellFormed`. The body may be a
`bind_method` name: setup
unfolds each definition that only names another constant, down to the extracted method.

`bind_entry` gives `entry.frame` and, for the `simplifying` form, `entry.result` and
`entry.memory` the `cil_loop_unfold` simp attribute in the current scope, and `bind_cutpoint` gives
it the generated state, so the loop tactics unfold them without naming them; see [loop
verification conditions](PROOFS-STEPPING.md#loop-verification-conditions). Loop proofs need not
pass `entry.loadN` and `entry.storeN`, which instantiate `cil_checked` lemmas that stepping
already uses.

`cutpoint stack memory` constructs the loop state; binders before `:=`, such as the home
references of an allocating entry's frame, come first. `cutpoint.checked` proves the selected
instruction satisfies the predicate and is its unique match; a missing or ambiguous match is an
error. The predicate only locates an instruction: the loop proof must establish that it is a loop
header and that execution reaches it.

For repeated instruction shapes, `bind_cutpoint name := body at location matching predicate
with frame` checks that particular instruction rather than requiring a unique predicate match.
`location` is an index into the emitted instructions; it is not a raw CIL byte offset. Reuse
`bind_loop` from `CIL.StructuralLabels` to select nested or sequential loops:

```lean extracted
bind_loop outer := Extracted.method0 [0]
bind_loop inner := Extracted.method0 [1]
bind_cutpoint cutpoint (frame : Frame) := Extracted.method0 at inner.latch matching
  (· matches .brtrue _) with frame
```

Structural loop occurrences are ordered by head index. Out-of-range locations and wrong instruction
shapes are rejected. Both forms accept binders for symbolic frames, and
`with frame, stack, memory` fixes the stack and memory too, so the generated state is the loop
head itself, such as the guard stack `[.scalar (.i32 (BitVec.ofNat 32 state.view.length))]` of a
span loop.

[Countdown](../Examples/Proofs/Countdown.lean) uses these commands without literal frame layouts,
allocation identifiers or instruction offsets. The author supplies the invariant, measure,
specification and preservation proof. Only requesting proofs elaborate the scaffold; ordinary
extraction certificates do not grow.

`CIL.Safety.LoopVC` supplies bounded verification-condition generation for explicit loop paths.
`cil_store_vc updated stored loaded writable := kind value using ready` derives numeric-store
progress, readback and retained write authority, then leaves the post-state obligation. The [loop
entry rules](PROOFS-STEPPING.md#loop-verification-conditions) and `cil_loop_continue` compose
frame entry, the first path and the invariant and measure obligations into the method's own
theorem. A failed encoding, access, path, invariant or decrease obligation cannot produce a
successful proof. The author supplies branch cases, next states, invariants, measures and any
remaining arithmetic; the tactics discover no invariant.

[FillWords](../Examples/Proofs/FillWords.lean) proves an arbitrary-length buffer fill this way,
with termination and preservation outside the writable region; [buffer
contracts](PROOFS-BUFFERS.md) describes its memory preconditions.

## Move a run that starts inside a region

Use `CIL.Safety.RegionRun` when two bodies share a suffix. For a list of `(method, lower)`
pairs, `inStarts` includes each method from its lowest listed pc. Prove three facts.

- `RegionClosed program region` keeps fallthroughs, branch targets and linked callee entries
  inside the region. For suffixes, use `RegionClosed.of_check` with `regionClosedCheck`.
- `RegionCoversHandlers program region` requires each method with exception clauses that
  the region touches to belong to it in full. For suffixes, use
  `RegionCoversHandlers.of_check` with `regionHandlersCheck`. A protected method can be
  absent or included from pc zero. The default proof handles programs without clauses.
- `AgreesOn program other region` requires equal program lengths, matching metadata and links
  for each included method and equal instructions at every region pc. `AgreesOn.set` and
  `code_agrees_of_drop` build it for one replaced body.

`run_congr_region` gives equal runs from any region pc, including faults.
`runFaulting_congr_region` also preserves the fault's memory, the memory after unwinding
and the exception object for a calling handler. A caller suffix can therefore include a call
to a whole method that catches an exception. A suffix starting inside a protected method
can miss the destination of a pending `leave` when `endfinally` resumes it.

Masking the code outside a region with holes (`.unadmitted`) makes it dead for `Embeds`, so
`run_refines` carries the suffix run on to a body with a different prefix, for example a suffix
after inline code to the same suffix after a helper call, one pc earlier.

A changed loop initializer can reuse a compiled termination proof. In `CountCalls`, the region
starts after the accumulator is initialized and includes the whole `Decrement` callee. Check
closure and agreement on that region, then apply `run_congr_region` at the loop guard with
the fuel and return value from the original proof. The consumer must still step the new prefix
and establish the invariant at the guard. Starting the accumulator at one establishes that
the remaining count plus the accumulator equals the input plus one modulo 2³². The original
decreasing measure proves termination for every input.

For a long suffix, import `CIL.Safety.Embedding.Suffix` and use
`CIL.Embedding.BodyRefines.of_relocated_suffix`. It uses one list equality:
`actual.code.drop start
= (expected.code.drop lower).map (Instruction.relabel (fun pc => pc - lower + start))`.
The expected prefix must contain only dead instructions. All branch targets in the suffix must be at
least `lower`. The constructor also requires equal method metadata except the static sites and link
table, equal static descriptor lists, and equal static lookups and call links at each moved pc. If
`lower = 0`, `start` must also be zero to preserve method entry.

The resulting map, `suffixRename lower start`, sends prefix pcs to zero and suffix pcs to `pc -
lower + start`. Pass the proof to `ProgramRefines.set_body` and then `run_refines`. This avoids
evaluating `sites` and `pick` for each instruction, so a suffix of a hundred instructions with
conditional, switch and native branch targets checks within the default heartbeat limit.

## Bind bodies to the extraction

Reusable execution and contract theorems are stated over a generic program and bound to each
extraction by a method-body equality. Prove those equalities with `cil_body` (from
`CIL.MethodBinding`, also imported by `CIL`) instead of `rfl`:

```lean
import CIL.MethodBinding

/-- The body a proof expects at index 1 of the program. -/
def double : CIL.Method :=
  { code := [.ldarg 0, .ldarg 0, .add, .ret], locals := [], returnsValue := true }

def program : CIL.Program := [{ code := [.ret], locals := [], returnsValue := false }, double]

theorem found : program[1]? = some double := by cil_body
```

An extracted method also carries its declared signature (`declared`), the layout tables shared by
the whole extraction (`environment`) and a call-link table (`links`), and an equality or an
embedding compares all of them with the extraction's. A bare literal such as `double` has the
default signature, with no parameters, a void return and localsinit, so it binds only to a method
declared that way. Start from the extraction's method and replace its code with `Method.withCode`,
which keeps the metadata and clears the pc-indexed link and static-site tables. Supply the links
for the instructions in the replacement body.

```lean extracted
import Extracted
import CIL.MethodBinding

/-- The extraction's method at index 1 with the body this proof expects. -/
def double : CIL.Method := Extracted.method1.withCode [.ldarg 0, .ldarg 0, .add, .ret]

theorem found : Extracted.program[1]? = some double := by cil_body
```

Do not write `{ Extracted.method1 with code := ... }`: a structure update copies the extraction's
link table and static sites, which are keyed by the extraction's pcs, so the update agrees with the
new code only where no call or static access moved. A body that reads statics sets the sites after
`withCode`, as in `{ Extracted.method1.withCode code with staticSites := [...] }`, one entry per
static access at the body's pc with the extraction's descriptor for it. A body with calls, constructions or
managed addresses states its link table after `withCode`,
in pc order, as in `{ Extracted.method1.withCode code with links := [(pc, link), ...] }`.
Each entry gives the extraction's binding at the corresponding pc. This is also the form for a body embedded into an
extraction with dead blocks, where the pcs of the calls differ:

```lean
import CIL.Embedding.Tactic

open CIL

/-- The one-argument method both bodies call. -/
def helper : Extraction.MethodRef :=
  { owner := .atom "Doc" "Doc" .classType, name := name!"Helper", hasThis := false,
    genericArity := 0, returnType := .atom "Doc" "Word" .valueType,
    parameters := [.atom "Doc" "Word" .valueType] }

/-- What an extraction emits: a dead block puts the call, linked to method 1, at pc 3. -/
def emitted : Method :=
  { code := [.ldarg 0, .br 3, .unadmitted 0, .call helper, .ret], links := [(3, .direct 1)],
    locals := [], returnsValue := true }

/-- The body the proof uses; its call is at pc 2, so its link is keyed by pc 2. -/
def literal : Method :=
  { emitted.withCode [.ldarg 0, .br 2, .call helper, .ret] with links := [(2, .direct 1)] }

theorem literal_embeds : MethodEmbeds [emitted] 0 literal := by cil_embed
```

A literal that does not bind is reported field by field. A difference in `declared`, `environment`,
`staticSites` or `links` prints `field declared:`, `field environment:`, `field staticSites:` or
`field links:` with the value on each side, and the layout tables as their counts. The `links` line
says to build the body with `withCode` from the extraction's method and to supply the links of its
calls after it, and the `staticSites` line says that `withCode` resets the sites and what entries to
supply after it. `cil_embed` adds the same
text when the static descriptor lists differ or a moved pc resolves another descriptor. The
`declared` and `environment` lines name no remedy: take both from the extraction's method.

A proof that steps through a call or a construction reads the link at its pc.
`cil_instruction_equations` states that read as `body_link{pc} : body.linkAt pc = some link` for
each keyed pc. The command checks once that the keys ascend (`method{n}_links_ascend` in an extraction) and proves each fact from the
table's entry
(`Extraction.linkAt_of_position`), read through named suffixes of the table as the code is. At
a `call` the table does not key, the command states `body.linkAt pc = none` from the suffix of the
block where that pc would sit (`Extraction.linkAt_eq_readHead_suffix`), after the entry before
that block, whose key is below the pc, so the kernel walks at most two blocks of the table. The
`cil_code` simp set unfolds an extracted method's named link `methodNLinkPC` to its constructor.
For a pc without a call the table is read by its listed keys, which costs the number of calls and
never gets stuck (`Method.linkAt_of_unlisted`). A template whose table a feature flag decides
gets no link facts. The stepping tactics read a call's link from these facts; without one they
evaluate the table of a literal body or of a named body that unfolds, which costs the table's
length per call, and only an opaque body needs the link as a supplied fact.

`cil_body` runs `rfl`, so the proof is the same kernel-checked `Eq.refl`. When `rfl` fails, it
evaluates both closed sides and reports, for each differing `Method` field, the first differing
index, both elements and both lengths:

```text
cil_body: rfl could not prove the method-body binding
method index 1
field code: first difference at index 1 (left length 6, right length 6)
  left:  CIL.Instruction.brfalse 10
  right: CIL.Instruction.brfalse 4
```

The left side is the extraction's body. An index past the end of the program is reported with the
program's length. The diagnostic is computed after the failure through compiled evaluation and is
never proof evidence; it also works for `Method = Method` goals.

### Methods by signature

Extraction numbers methods by the reachable call graph, so adding or reordering a callee renumbers
unrelated methods and breaks every literal index. Name them by their exact emitted signature
(`Extracted.signatures`) instead, with `import CIL.MethodIdentity`:

```lean excerpt Examples/Proofs/CountCalls.lean
bind_method countCalls countBody := "System.UInt32 Examples.Loops::CountCalls(System.UInt32)"
bind_callee decrement decrementBody :=
  "System.UInt32 Examples.Loops::Decrement(System.UInt32)" from countBody
bind_call decrementSite := decrement from countBody

def decrementContract : MethodContract W32 W32 where
  args x := [.scalar (.i32 x)]
  results v := [.scalar (.i32 v)]
  pre _ _ := True
  footprint _ := []
  post x _ _ v := v = x - 1

theorem decrement_holds : decrementContract.Holds Extracted.program decrement := by
  rintro x m -
  refine MethodContract.Holds.intro m.enterActivation _ ?_ (Confined.enterActivation _ m) rfl
  cil_checked_steps
```

`bind_method` defines `countCalls` (the index), `countBody` (the extracted body) and the `rfl`
theorems `countCalls.signature` and `countCalls.found` (`@[cil_code]`). `bind_callee` also requires
the parent to call that method, by the link of the call site, and adds `decrement.call`, the
instruction at its call site, a `call` over the method it names, and `decrement.link`, its link
(`from countBody [k]` selects one of several); expected bodies take the index as a parameter of their
link table, so `links := [(pc, .direct decrement)]` survives renumbering. A statement about the callee alone runs it by that index,
as in `invoke Extracted.program 8 decrement [.scalar (.i32 x)] memory`, which returns
`.ok (memory.enterActivation, [.scalar (.i32 (x - 1))])`. [CountCalls](../Examples/Proofs/CountCalls.lean) proves
the contract above and the loop that calls the helper through it.
`method_named "sig"` is the bare index as a term. A missing signature lists the methods with the
same name, or every method; a duplicate lists each index; a parent that does not call the method
lists what it does call:

```text
no extracted method has signature
  System.UInt64 Examples.Overloads::Pick(System.Int64)
methods named Pick:
  [3] System.UInt64 Examples.Overloads::Pick(System.UInt64)
  [4] System.UInt32 Examples.Overloads::Pick(System.UInt32)
```

When a helper's name is not stable, bind it by call shape instead: `bind_callee left leftBody :=
call 2 from rootBody [1]` binds the second call in `rootBody` with two arguments, and emits the same
theorems with the signature read from the table. Without `[k]` there must be exactly one such call;
otherwise the error lists each site's pc and callee.

The signature is the Cecil full name, matched exactly. Resolution only locates an index; the body is
still bound by the kernel and the extraction certificate. `bind_import` reports a missing import
signature the same way, listing imports with the same name or every import, and says when the
extraction has no imports.

### Loop heads and call sites

Inside a method, name positions by structure instead of by pc, so a statement inserted elsewhere
moves the label with the code (`CIL.StructuralLabels`):

```lean extracted
import CIL.StructuralLabels

bind_loop reduce := rootBody [1]     -- the second loop head in pc order
bind_call after := step from rootBody [1]

theorem body : (rootBody.code.drop reduce).take 4 = [.ldloc 0, .ldc_i4 3, .sub, .stloc 0] := rfl
```

A loop head is the target of a branch at the same or a later pc. `bind_loop` defines `reduce` and
`reduce.latch`, the last pc branching back to it, and `reduce.backEdge` checks both. `bind_call`
names a `.call` to a bound method, by its link, and adds `after.call` and `after.link`. The `[k]` is needed only when there are
several; without it every candidate is listed:

```text
rootBody has 2 loops; select one with [i]:
  [0] head pc 3, back edge from pc 5
  [1] head pc 6, back edge from pc 7
```

Labels are computed from the compiled layout, so a compiler that rotates a loop moves its head; a
cutpoint that must survive that rotation, such as `Examples/Proofs/Countdown.lean`, keeps a
unique-instruction predicate.

### PDB local names and source locations

When a portable PDB matches the assembly (next to it, or embedded), extraction also writes
`Symbols.lean`, the module `ExtractedSymbols`; `Extracted.lean` is byte-identical either way. A
proof that imports it can name locals by their C# names, resolved in the scope that contains a pc:

```lean extracted
import ExtractedSymbols

theorem stores :
    sumBody.code[atWide + 1]? = some (.stloc (local_named sum "carry" at (atWide + 1))) := rfl
```

A name used for one slot needs no `at`; a name the PDB gives two slots, such as `carry` declared in
two sibling blocks, is an error listing each slot and range until `at pc` picks the innermost scope
containing it. Compiler temporaries and values the compiler keeps on the stack have no name and keep
their index; a missing name lists the method's named locals. Importing `ExtractedSymbols` without a
matching PDB fails verification with that reason, naming the assembly and method. Consumer packages
import it like `Extracted`, directly or through their own modules, in `leancil verify --proof-root`
and `leancil verify-batch`. Only proofs whose imports reach it compile it, replay it and bind its
hash into their cache key, so a PDB-only change rechecks those proofs and no symbol-free proof.

With the module imported, `cil_body` and `cil_embed` failures end with the nearest sequence point of
the actual pc they report:

```text
source of actual pc 23: Names.cs:12:9
```

Extraction errors for an unsupported instruction add `Source: Names.cs:16:21` after the method
whenever the PDB is present, imported or not. Source paths are relative to the directory the method
documents share. Without a PDB every message is unchanged.

### Bodies modulo dead code

A profile can make the extractor emit dead blocks of holes, `.unadmitted` with the raw opcode of
each pc, that shift every later branch target. That breaks a `cil_body` equality even though
reachable behaviour is unchanged, so `cil_embed`
(from `CIL.Embedding.Tactic`) proves the weaker `MethodEmbeds` relation instead: every live
instruction of the literal body appears in the extracted method at a mapped pc, with its code
targets mapped the same way and its fallthrough kept adjacent. The literal body must carry the
extraction's `declared` and `environment`, and for a body with calls the links of its own code, so
build it with `Method.withCode` from the extraction's method as shown above. Keep the proof over
the literal body and transport it with the lemmas in `CIL.Safety.Embedding.Simulation`:

```lean
import CIL.Embedding.Tactic
import CIL.Safety.Embedding.Simulation
import CIL.SymbolicExecution

open CIL.Safety
open CIL (Method MethodEmbeds)

/-- Returns argument 1 on both paths; pc 4 is reached only by the branch. -/
@[cil_code] def body : Method := {
  code := [.ldarg 0, .brfalse 4, .ldarg 1, .ret, .ldarg 1, .ret]
  locals := [], returnsValue := true }

/-- `body` as a profile-specific extraction emits it, with a dead block before the branch target. -/
def extracted : Method := {
  code := [.ldarg 0, .brfalse 6, .ldarg 1, .ret,
    .unadmitted 0, .ldc_i4 9, .ldarg 1, .ret]
  locals := [], returnsValue := true }

theorem bound : MethodEmbeds [extracted] 0 body := by cil_embed

-- A run proved over the literal body holds for the extraction with the same fuel.
example {fuel : Nat} {args : List Value} {memory : Memory} {result : Memory × List Value}
    (run : invoke ([extracted].set 0 body) fuel 0 args memory = .ok result) :
    invoke [extracted] fuel 0 args memory = .ok result := bound.invoke run
```

An expected body can be a shared template with local flag and callee parameters. Use `cil_embed
[sse, avx, called]` when those hypotheses equate the parameters to the extraction's concrete flags
and callee indices. The tactic rewrites only the supplied facts before alignment and unfolds local
definitions; it does not infer flag equalities from the extracted code, and it rejects relevant
parameters that remain open. The kernel checks the rewrite proof and the complete instruction
map, including branch targets and callee indices. The no-argument form handles closed bodies.

One template and one open theorem about it thus bind to every valid profile, shifted branch
targets included. To remove an irrelevant open argument, supply the definition that ignores it in
the fact list; reduction justifies the removal, with no assumption about that argument's value.

`bound.certificate` transports an `InvocationCertificate` and `bound.descriptors` the program's
static descriptor list. `ProgramRefines.set` composes several bound methods. Both runtime and
declared exception identities transfer. `bound.raises` transports `Raises`, `bound.holds` an
`OutcomeContract.Holds` with both
clauses (from `CIL.Safety.Embedding.Outcomes`), and `Embeds.invoke_raise` states the actual fault,
whose pc is the one the map assigns in the throwing method. Other faults, including fuel exhaustion
and the fault of a hole, do not transfer. The pc map is computed outside the kernel and then checked by
it, so the kernel rejects a wrong map without trusting it. A changed reachable instruction or an
inserted live one is reported by expected and actual pc:

```text
cil_embed: the expected body does not embed into the extracted method
method index 0
expected pc 1 maps to actual pc 1
  expected: CIL.Instruction.brfalse 4
  renamed:  CIL.Instruction.brfalse 6
  actual:   CIL.Instruction.brfalse 4
  code target differs: expected target 4 maps to actual pc 6, but the actual instruction targets 4; actual pc 4 (CIL.Instruction.ldc_i4 0x00000009#32) is not the image of any live expected pc
```

The kernel check takes about 0.12 s for a 202-instruction body and 1.3 s for 1,414 instructions. See
[method-body embedding](SOUNDNESS-EXECUTION.md#method-body-embedding) for the exact conditions and
limits.

An extraction can also declare locals the literal body never uses. Exact-memory embedding covers
dead locals that trail the body's own locals and are references or spans initialized to their empty
value or left unmodeled. These cover byref, pointer, `Span<T>` and `ReadOnlySpan<T>` locals; spans
require an element width greater than zero and less than `2^64` bytes. For those, `cil_embed` proves
`MethodEmbedsDeadLocals` instead, and the same proof covers extractions with and without them (from
`CIL.Safety.Embedding.DeadLocals`):

```lean
import CIL.Embedding.Tactic
import CIL.Safety.Embedding.DeadLocals

open CIL

/-- Reads its one local, a null reference, then returns argument 0. -/
@[cil_code] def stored : Method := {
  code := [.ldloc 0, .pop, .ldarg 0, .ret]
  locals := [.nullRef], localKinds := [.reference], returnsValue := true }

/-- `stored` with two unused reference locals after its own, as a profile can extract it. -/
def storedDead : Method := {
  stored with
  locals := [.nullRef, .nullRef, .unmodeled]
  localKinds := [.reference, .reference, .reference] }

theorem stored_invocation (memory : Safety.Memory) (value : W32) :
    Safety.invoke [stored] (executionBound [stored] 0) 0 [.scalar (.i32 value)] memory =
      .ok (memory.enterActivation, [.scalar (.i32 value)]) := by
  cil_checked_steps

theorem stored_dead_embeds : MethodEmbedsDeadLocals [storedDead] 0 stored := by cil_embed

theorem stored_dead_returns (memory : Safety.Memory) (value : W32) :
    Safety.invoke [storedDead] (executionBound [stored] 0) 0 [.scalar (.i32 value)] memory =
      .ok (memory.enterActivation, [.scalar (.i32 value)]) :=
  stored_dead_embeds.invoke (stored_invocation memory value)
#print axioms stored_dead_returns
```

`.raises`, `.method_holds` and `.holds` transfer as for `MethodEmbeds`. A numeric dead local, such
as a flag only one architecture's path reads, requires the allocation refinement below: its home
shifts later allocation identities. A dead local before a kept one also changes the kept local's
operand. Span slots retain their width, mutability and empty or unmodeled state; padding does not
create or change any allocation.

For numeric or interspersed dead locals, keep the extracted declarations and original local indices
in the expected body and use ordinary `MethodEmbeds`. Unreachable code can still be omitted or
marked as holes (`.unadmitted`). This route preserves the identities of later parent and callee allocations
and so retains exact final memory; use it when a postcondition names fresh references.

To omit numeric or interspersed declarations from the proof body, import
`CIL.Safety.AllocationRefinement` explicitly; `import CIL` leaves this optional proof library
unloaded. Its dependencies still undergo the normal build and kernel replay when a consumer uses
them. `LocalIndexMap.keep`, `.skip` and `.nil` describe the retained declarations in order.
`LocalDeclarations` checks matching retained kinds and initializers and requires each inserted
initializer to satisfy `InitializerFits` for its kind. `LocalDeclarations.skip` takes the kind,
initializer and this proof before the remaining declarations. It admits valid scalar, vector and
aggregate values, null managed slots and unmodeled values. Private initialized
homes are written outside the entire mapped allocation image, preserving caller bytes and
permissions. `MethodRenaming` checks the target code's relocated local operands, and a home on the stack
names the relocated slot (`LocalIndexMap.value`); method indices,
call targets, profiles, return metadata, layout environments and static sites stay exact.
`ProgramRenaming` pairs every source method with the target method at the same index.
Both methods in each pair must have empty exception tables. The target extraction can include
additional methods with `catch` or `finally` clauses beyond the source program's last index.

This entry route requires `OrdinaryFrame` on both sides: `opaqueVectorLocals` and
`parameterHomes` are empty. Retained initializers stay exact, including initialized numeric helpers;
their successful setup is derived from the actual source execution. Local widths must fit the native
range; span element widths must be positive and less than `2^64`, and every span field of a struct
local must lie inside the struct. These metadata conditions are explicit and checked; target
frame-entry success is not assumed.

Starting from the same well-formed memory with bounded static bindings and bounded string
literals, `ProgramRenaming.invoke_scalars` transfers a successful checked invocation with the same
fuel and exact scalar results. Its final memories satisfy `BytesBelow` at the initial allocation counter:
the caller's allocations, bytes and authority agree exactly. They satisfy `SlotsAgreeBelow` too:
collection states agree on caller identities, and a caller field holds the same reference
in both wherever the source holds null or a caller
reference, while a field holding a fresh object may name another identity in the target.
`invoke_confined` carries a `MemoryBelow` preservation claim, field references included, from the
initial memory to the target's final memory. `ProgramRenaming.raises` transfers a
`.runtime` exception and additionally requires valid initial arguments. This allocation
renaming theorem does not cover `.declared` exceptions. These theorems use the proved complete
dispatcher internally. The allocation relation extends through local setup, nested calls,
constructors, static allocation and `localloc`; frame ownership and expiry remain checked.
Each frame reserves its activation identity before allocating local or parameter homes, and
`Memory.WellFormed` keeps every frame label below the allocation counter, so the paired runs order
frame labels alike from any well-formed initial memory. A span field can keep a stack buffer
owned by its own frame or an older frame. Allocation renaming preserves both owners and their
order, so assigning a callee's buffer to a caller's field fails even when the caller allocates the
field after the buffer.

`MethodContract.Holds.of_allocationRenaming` transfers the original complete contract, including its
precondition and footprint. Supply proofs that the precondition establishes well-formed memory,
bounded static bindings and bounded string literals (`Memory.LiteralsBounded`), that every output
its postcondition admits encodes as scalars, and that its postcondition is preserved by
`BytesBelow` and `SlotsAgreeBelow` on the initial caller prefix, given that the target's final
memory has allocated past that prefix. The adapter derives confinement from the actual paired
executions; it does not replace the contract with a weaker one.
A contract whose precondition names only fields and objects does not establish memory readiness;
`MethodContract.fromReadyMemory` adds it to the precondition, and `Holds.fromReadyMemory` proves
the result from the contract's own proof, so the transfer states the contract for every initial
memory a caller can hold ([LinkedNodes](../Examples/Proofs/LinkedNodes.lean)).

Extra homes change counters and fresh references, so this transfer is not exact-memory transport.
Arbitrary reference results and postconditions naming fresh allocations need a statement modulo
the allocation relation. For the exact-memory subset, use `cil_embed` and
`MethodEmbedsDeadLocals` as above.

### Generated profile templates

Create ordinary extractions for the profiles your proof supports, then combine them:

```sh
leancil extract Dispatch.dll 'Dispatch::Choose(uint,uint)' scalar scalar
leancil extract Dispatch.dll 'Dispatch::Choose(uint,uint)' sse42 x64-sse42
leancil extract Dispatch.dll 'Dispatch::Choose(uint,uint)' v3 x64-v3
leancil templates shared scalar sse42 v3
```

The command reruns exact extraction checking for every input and requires the same assembly bytes.
`shared/Templates.lean` defines each method once, with a profile parameter, an environment parameter
for the extraction's layout tables, parameters for the feature flags it reads, and managed callee
indices keyed by full method identity. Each `Templates.InputN` namespace contains the closed raw
bodies, argument metadata, links, layout environment and reachability masks for that input.
Lean defines each input method with `cil_decoded_method` over `Method.ofClosed?`.
For an extraction that binds exception constructions to CoreLib constructors, even a single caller,
the namespace also holds each bound caller's binding, the pins, platform table and constructor
image its source body reads, and the appended CoreLib rows over that input's local methods. A row's
template takes its callees, including the getter declarations after the program, as parameters
like a local method's.
The templates command checks each extraction before it writes the shared module. A decoder
refusal identifies the method and its first refused live instruction. When profiles have the same
observed flags, Lean compares their decoded instructions and their links under one numbering of
the callees. A disagreement identifies its first pc before the command writes the templates.
Inputs may also be extractions of different entries that reach a common method. Every input of
a method must agree on its raw opcodes and frame. Lean compares the declared signature and callable
slots by value, because each extraction spells its layout identities its own way. A disagreement
names the field and both extraction directories.
The shared method takes each instruction from those decoded bodies. Every IL instruction keeps
its pc. At a missing flag combination each pc contains a hole with its original opcode.
`cil_instruction_equations` generates kernel-checked equations for each position.
For each input containing the method, `Templates.methodN_inputJ_code` proves by `rfl` that its
flag assignment selects that input's decoded code for arbitrary profile, environment and callee
parameters. `Templates.methodN_inputJ_links` checks the link table for the same assignment.
Each link comes from the selected decoded body, with its extracted method indices relocated to
the caller's callee parameters. Here `J` counts the inputs containing that method, in the order
supplied.

`TemplateBindings0.lean`, `TemplateBindings1.lean`, and so on each import `Extracted` and
`Templates` and prove `Extracted.program[i]? = some (Templates.methodN ...)` by `rfl`, including
all metadata and callee indices. The binding passes `Extracted.profile` and `Extracted.environment`,
and supplies the original indices for the callees. The exact binding ties the entire instantiated method to
the independently checked extraction. The extraction carries the byte, specialization and decoder
evidence, including `Extracted.method0_decoder_eq`, `Extracted.method0_decoded` and
`Extracted.method0_decoded_code` for the entry method.
Compile a binding only against its corresponding extraction,
recorded in `templates.json`. Add the shared module and selected binding module to your proof
package, import that binding from the consumer proof, and run `leancil verify` with that
extraction and proof package. The templates command generates proof source; it does not replace
Lean checking or verification of the extraction.

The command writes every file with LF line endings and accepts these options:

| Option | Effect |
| --- | --- |
| `--check` | Write nothing; fail, naming each file, unless the output holds exactly what the command would write and no other `TemplateBindingsN.lean`. |
| `--namespace name` | Use `name` in place of `Templates` for the shared bodies; the bindings and `templates.json` name them there. |
| `--omit-equations` | Leave out each body's `cil_instruction_equations` line and its `#print axioms` line, and keep `import CIL.InstructionEquations`. `templates.json` records `instructionEquations: false`. |
| `--module file.lean` | Write the shared module to `file.lean`, which must lie under the output directory; the bindings import it by its path from that directory, and `templates.json` records it as `module`. |

Only the input profiles receive extraction bindings. Unselected combinations of observed flags
produce unsupported instructions, and no correctness claim about another extraction follows from
generating a template. The full profile remains an explicit parameter; a behavioral proof must
relate its feature fields to the flag arguments it uses. Profiles that produce different metadata,
different instruction counts, or different instructions under identical observed flags are rejected.
Template comparison uses typed operation records. For scalar helpers it compares the function,
arity and the operand widths or signedness that affect that function. Lean decodes the selected
body and checks its exact instruction equations against the corresponding input extraction.
Static descriptors are retained when their complete metadata agrees across the selected profiles,
including field identities, bytes, initializer indices and arguments. Different static metadata is
rejected rather than remapped. Template generation refuses a callee slot after the program other
than a constructor image's getter declarations, such as an import slot.

For inputs with 128-bit vector locals, the templates command reads the opaque slot lists
from Lean before comparing the profiles' frames.

### Instruction equations for parametric bodies

A body written once for every profile takes its feature flags and callee indices as parameters and
keeps each feature-dependent instruction as an `if`, padding the other profile's side with
a hole (`.unadmitted`) so every profile has the same pcs. `cil_instruction_equations` (from
`CIL.InstructionEquations`) states one `@[cil_code ↓]` equation per pc for such a body, the same
`code[pc]? = some op` equations it states for each method of an extraction, so a lookup rewrites by
one equation instead of unfolding the body:

```lean
import CIL.InstructionEquations
import CIL.Safety.SymbolicExecution

abbrev unreachable : CIL.Instruction := .unadmitted 0

/-- The parameterless method the body calls under AVX2. -/
def helper : CIL.Extraction.MethodRef :=
  { owner := .atom "Doc" "Doc" .classType, name := name!"Helper", hasThis := false,
    genericArity := 0, returnType := .atom "Doc" "Word" .valueType, parameters := [] }

/-- The external AVX2 feature getter that the call resolves in the model. -/
def avx2Getter : CIL.Extraction.MethodRef :=
  { owner := .atom CIL.Extraction.intrinsicsScope "System.Runtime.Intrinsics.X86.Avx2" .classType,
    name := name!"get_IsSupported", hasThis := false, genericArity := 0,
    returnType := .primitive .boolean, parameters := [] }

def body (sse42 avx2 : Bool) (callee : Nat) : CIL.Method :=
  { profile := { sse42, avx2 }, returnsValue := true, locals := [],
    links := [(2, .direct callee)], code := [
    .call avx2Getter, .brfalse 4,
    if avx2 then .call helper else unreachable,
    if avx2 then .ret else unreachable,
    if avx2 then unreachable else .ret] }

cil_instruction_equations body

-- body_instruction2 (sse42 avx2 : Bool) (callee : Nat) :
--   (body sse42 avx2 callee).code[2]? = some (if avx2 = true then .call helper else unreachable)
-- cil_lookup fetches through the equation and decides the `if` from the fact.
example (sse42 avx2 : Bool) (callee : Nat) (wide : avx2 = true) :
    ∃ op, (body sse42 avx2 callee).code[2]? = some op ∧ op = .call helper :=
  ⟨_, by cil_lookup [wide], by with_reducible rfl⟩
```

A body whose code length depends on a parameter, such as an `if` around a whole block, is rejected
with the first pc that is not determined. Only the kernel checks the equations. The command also
states `body_link{pc} : body.linkAt pc = some link` for each call site, `.direct callee` at pc 2
above, when the body's table is the one its code implies or an explicit table whose keys are
literals. It declares `body_suffix{start}`, the code from every 16th pc
on, and `body_suffix{start}_placed`, and proves each equation from the suffix that starts its block, so the equations cost time linear in
the body's length: about 6,400 heartbeats each from 250 to 4,000 instructions, as
[instruction lookups](performance/InstructionLookups.md) records.

### Field and value shapes

An extraction states once how its methods resolve each distinct operand of a reachable `ldfld`,
`ldflda` or `stfld`, and of a reachable `ldobj`, `stobj`, `initobj`, `cpobj` or `sizeof`.
`Extracted.fieldRef{k}` holds a field operand as a `CIL.Extraction.FieldRef` and
`Extracted.valueType{k}` a type operand. `cil_field_shape` and `cil_value_shape` (from
`CIL.Safety.ResolutionFacts`) declare `Extracted.fieldRef{k}_shape` and
`Extracted.valueType{k}_shape`, which give `CIL.Method.fieldShape` or `CIL.Method.valueShape` of
the operand for every method whose environment is `Extracted.environment`. Each fact costs one
kernel check, however many sites and methods use the operand, and the `cil_code` simprocs
`reduceFieldShape` and `reduceValueShape` read a method's shape of the operand from it. The
`cil_step` simprocs `reduceFieldLoad`, `reduceFieldStore` and `reduceFieldAddress` step a class
field access by the equation for its slot, with the owner shown as the operand writes it, and a
struct load or store by the offset and width of its shape. For `ldflda`, the shape fixes the
offset used by the checked pointer addition. The receiver determines whether the resulting
reference is writable or readonly. A closed method and operand without a fact resolve by
compiled evaluation to the literal shape a fact would state, which the kernel checks again.
`set_option cil.requireFieldShapeFacts true` reports a missing fact as an error, so a proof can require that every field step reads a fact. `cil_checked_steps`,
`cil_contract_steps` and the loop steppers use the same resolved field shape. For a field address, supply the
pointer-addition fact directly.

The extraction lists a `LayoutUse` for each struct construction, local and parameter home that
requires one. A field operand identifies its owner, field index, metadata name and held type.
`Method.fieldShape` reads the offset and width from the checked layout for the selected profile.

`Extracted.rawLayout{k}` is the raw metadata row at layout index `k`, and `Extracted.rawLayouts`
lists those rows in index order.

For a closed generic struct, including a runtime value tuple, `Extracted.layoutIdentity{k}`
stores the checked UTF-8 bytes of its fully scoped name at layout index `k`. The layout row
and decoded operands, including call signatures, share that definition. Decoded owners and
signature types also share the runtime, intrinsics and memory assembly scopes with the model table,
including types with no layout row. Closed execution proofs can use `rfl` for these comparisons.
After projecting the returned values or another decidable result from `CIL.Safety.invoke`,
`decide` also compares the result or the located fault.

`CIL.LayoutEnvironment.fieldShape` resolves a struct field to the offset and width of its
checked layout entry when the operand holds the field's declared tag. For an enum,
`Extraction.fieldKind?` requires an immediate `TypeExpr.primitive` of one of the eight integer types
`System.SByte`, `System.Byte`, `System.Int16`, `System.UInt16`, `System.Int32`, `System.UInt32`,
`System.Int64` or `System.UInt64`. The enum has that integer's field kind. Other struct fields
must match their primitive kind, struct index, or vector width and element lane. A class instance
field resolves to the model slot of its index. `valueShape` gives runtime models the storage width
of integer and floating-point vectors. A vector operand on a raw object instruction must have a
supported integer element.

Every object instruction names the `valueType{k}` constant of its type operand. A primitive
load or store steps through its width and signedness, a struct through its checked size, and
an integer vector through its transfer width. A span load forwards a span view and steps as
`nop` when the stack's top is one; a null reference faults as a null dereference and any other
operand as an invalid state.

The first fact of an environment names suffixes of its layout lists,
`Extracted.environment_rawLayoutSuffix{start}` and `Extracted.environment_layoutSuffix{start}`
with their `_placed` lemmas, as `cil_instruction_equations` does for code. A struct field, a
class field holding an array of a struct and a struct type operand are then checked from their
layout entries alone, read from the suffix that starts the entry's block. The first field fact of
a struct also names its two layout entries, `Extracted.environment_rawLayoutSuffixEntry{k}` and
`Extracted.environment_layoutSuffixEntry{k}` with their `_found` lemmas, and suffixes of their
field lists, so a field fact reads one block of fields and refers to the entries without
restating them. The facts of an extraction then cost time linear in its layouts, fields and
distinct operands. The compiled resolver proposes
each shape and the kernel checks it; a fact that misstates a shape fails to elaborate.

### Methods defined from their decoder

For every method with valid evidence, `MethodEvidenceValid.decoded` states that closed decoding
produces that method, including its frame, code, links and static sites. The theorem
`MethodEvidenceValid.ofBody?` gives the same result from the pinned body and metadata.

`cil_decoded_method name := decoder` (from `CIL.Extraction.DecodedDefinition`) defines `name` as the
method returned by a closed decoder. `Method.ofClosed?` returns a typed error for an invalid
frame or prefix, or the pc and opcode of the first reachable hole. `Method.ofRaw?` returns an
optional method. The decoder takes the link table as given: a `call` and a
`newobj` name their method's metadata, and the table states the method index, and for a
construction the allocation, each enters, which `Extraction.ManagedCallsValid` checks against the
raw site. Compiled code evaluates the decoder, and the command writes the result as constructors
over numerals, except that a field whose type is that of a constant passed to the decoder, such as
the profile, the environment and the link table, is written as that constant, and a
zero-initialized struct local is written as `.aggregate (List.replicate size 0)`, the term an
template's frame and `make_fitting_local` hypotheses name. In a method with a constrained call or a dead site,
the command writes aggregate identities with the expressions from the environment's raw layouts.
The kernel then checks the theorem, named with the suffix `_decoder_eq`, that
`decoder = .ok name` for a closed method or `decoder = some name` for an optional method,
and the `@[cil_code]` facts named with the suffixes `_profile`, `_locals`,
`_localKinds`, `_returnsValue`, `_staticSites`, `_declared`, `_environment`, `_links`,
`_opaqueVectorLocals` and `_parameterHomes`; for an extraction's first method they are
`Extracted.method0_decoder_eq`, `Extracted.method0_profile` and so on. For a `Method.ofClosed?`
decoder, the `declared` field and the `Extracted.method0_declared` fact use the signature
constructor with the closed method's parameter and return type expressions. The extraction derives
`Extracted.method0_decoded` from the closed equation and the validated specialization.
It states that decoding the original method at its type arguments gives the same method.
For a multi-method constructor image, `from_rows runtimeRows_eq runtime_validated` derives
the same decoder equation from the image's checked rows. The kernel checks the method at its
exact row index. Other methods establish their decoder equations by reduction. Admission checks
the instructions at live positions. The form
`cil_decoded_method name [operand, ...] := decoder` writes each matching field or closed type
operand as its listed constant. The method can then use the facts from `cil_field_shape` or
`cil_value_shape`. The command rejects a listed constant that names no operand.

`cil_evaluated name : type := term` writes the value of a closed term as a literal. It accepts
`Extraction.RawMethod`, `Runtime.Net11WinX64.BoundCaller`, `List String`, `Extraction.ManagedPackage`
and the pair of executable method rows and getter declarations returned by `constructorImage.rows?`.
The kernel checks `name_eq : term = name` by reduction. A term of type `Option type` must
evaluate to `some`, and the checked equation is `name_eq : term = some name`. The command
refuses a term that depends on `sorryAx`.

Constructor literals reference definitions of the current module for shared values such as assembly metadata.
Compiled code evaluates the source term through `name.compiled`.
The extractor emits a bound caller, the signatures of a program with appended CoreLib rows and a single caller's bound package this way.
For a bound first caller, `Extracted.method0Binding_eq` proves that binding the source body and original method returns `some method0Binding`.
The body, original method and links are fields of that checked value.
In a multi-method extraction, `Extracted.runtimeRows_eq` proves that building the runtime rows returns `some runtimeRows`.

The extractor defines every method this way. It refuses a method with a live instruction that does
not decode, or with a live call or construction whose operation differs from the one its decoder
gives, and names that instruction's IL offset, opcode and pc. A constrained prefix decodes with its
adjacent instance `callvirt` or static `call`. A bare `ldstr` decodes to a string literal with
the text bound to its metadata token. Lean checks the exact UTF-16 code units of the `#US` entry,
including both units of a supplementary character. For U+0080 through U+00FF, Lean accepts
both the ECMA-335 terminal flag and the flag emitted by the .NET metadata writer. A recognized throw erases its message and constructor,
then raises the constructed exception at the raw `throw` pc, unless its construction is bound to its
CoreLib constructor; see [bound constructors](SOUNDNESS-EVIDENCE.md#folded-instruction-patterns). A
folded type test over closed type arguments produces its decided word or branch. A branch or switch
into a fold's interior disables that fold. A direct managed tail call retains its prefix and target.
An indirect call requires a callable catalog, and a field token requires the method's static site.

Each dead pc carries `.unadmitted` with its raw opcode. Argument homes use the same certified
mask. The generated definition has this form

```text
cil_decoded_method method0 := Method.ofClosed? profile environment method0Links method0Reachable
  method0Closed method0RawArguments
```

The optional list before `:=` names the operands used by the decoded instructions, for example
`[fieldRef0, valueType0]` for a field access and an object instruction. The extractor follows the
definition with `cil_instruction_equations method0` and `cil_resolution_facts method0`. Stepping
reads the method through its `cil_code` facts and `Extracted.program_method{n}` equations.
