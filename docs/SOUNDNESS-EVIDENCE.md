# Extraction and contract evidence

<!-- audience: maintainers -->

## Independently checked extraction evidence

`TranslationValid rawLayouts computedLayouts assemblies platformDefinitions methodEvidence imports
program` checks one record per emitted method in program order. It checks every body against the
same pinned assemblies and platform definitions. The verifier kernel-replays and structurally
audits `Extracted.translation_valid`; an unrelated theorem, non-theorem or different program/import table
cannot substitute for it.

| Evidence | Independently checked relation | Remaining assumption or limit |
| --- | --- | --- |
| Layouts | Require one row per type identity, recompute field placement and size, and check use sites and bounds | Faithful raw metadata, including the byref-like declaration marker, and runtime layout correspondence |
| Specialization | Substitute closed method/owner arguments through signatures, locals, operands and calls, including the owner segment of an external call identity (`scope::result owner::member`, open owners spelled `!!n`/`!n`); preserve control flow | Faithful raw definitions and admitted constraints |
| Feature flow | Entry, transfers, joins, required successors, reachable mask and feature-dependent operations | No complete concrete CLI simulation for every opcode |
| Method body decoding | Decode the bytes the extractor emitted for a body (tiny or fat header, every standard opcode, branch targets as instruction indices) through the token table and compare `maxStack`, `initLocals`, the locals and every instruction with the original definition | That the bytes are the method's body in the image (reconfirmed by the opt-in [deep verification](CLI.md#deep-verification)) and the PE container stay trusted; filter and fault clauses are rejected by kind |
| Metadata binding | Decode the table rows, heap entries and signature blobs each method carries and check every token-table entry, every local type and the method's own definition against them, including generic import descriptors and their open signatures and closed arguments | That the carried bytes are the image's, that each platform definition states its type as the platform assembly defines it, public key tokens, imported implementation definitions, raw layout content, imported layouts, dispatch catalogs, static data and generic parameter constraints |
| Scalar flow | Complete stack kinds, raw maximum stack, joins/backedges, call arguments/results, homes and returns | Unknown types remain opaque |
| Scalar translations | Exact literal values, arithmetic, comparisons, conversion flags and branch targets | Other operations require specialized checks or retain stack-effect fallback |
| Managed/imported calls | Target slot, scoped identity, full signature, argument count, receiver and result | An import slot does not prove its implementation contract |
| Call links | The emitted link table's keys ascend and are pcs of the code. Each entry matches the link its instruction implies. | A direct link to an import selects its slot. The handler or imported contract supplies its behavior. |
| [Selected integer fields](#selected-integer-field-operands) | Check the raw `ldflda` token, field reference, intervening argument expressions and selected call together | Only the supplied handler models a read or exchange |
| Declared signature | The method's receiver kind, parameter types and return type equal those of its closed raw method | Faithful raw metadata |
| Environment | Every method's environment is the program's raw and computed layout tables, which `LayoutsValid` recomputes | Layout correspondence, as for Layouts |
| Constrained calls | Resolve serialized interface/override declarations to the emitted closed direct target | Complete metadata serialization; no general vtable/boxing model |
| Static values | Checked execution yields emitted bytes without circular reads of the values being justified; unknown values have no initializer and are read only from the caller's binding | Initializer recognition and deployment initialization/immutability |

For each external call operand in the body's token table, `BodyDecodes.externalTarget` binds
the typed reference and the target identity to the same resolved metadata member. A generic
import may use the closed contract spelling of that member. Hardware family selection reads the
closed owner, metadata name, signature and type arguments. The hardware row binds its own open
declaration and external spelling before the decoder keeps the call.

For a supported `MemoryMarshal` member, `RuntimeModelsAgree` checks the kept call against its
declaration, closed operand and checked layouts. Both element widths of `Cast` and the transfer
kind of the read and write operations come from the model. At a site with no link, a missing
overload or layout leaves an opcode-tagged hole that the validator accepts only at an unreachable
site. At a linked site the decoder keeps the call, and `ManagedCallsValid` refuses the method
because no import slot binds a generic `MemoryMarshal` member.

The extractor binds reachable managed calls from the resolved target graph. It records runtime
model sites during metadata validation and reads class field descriptors from their CIL operands.
Ordinary extraction emits the decoder inputs and evidence. Shared templates and proof outlines
also use per-instruction descriptors to compare methods and name their operands. For arithmetic,
comparisons, conversions and stack operations, proof outlines read the opcode from Cecil. The Lean
decoder checks the corresponding method bytes.

The evidence proves that each method's entire instruction list equals the decoding of its closed
body (`MethodEvidenceValid.code_eq`, from the closed decoding check). The feature validator
compares each live instruction outside a fold with its raw instruction. At a reachable instruction
that no binding decodes, outside a fold or at a type fold role, the scalar validator relies on the
equality for value encodings; at a fold site whose role fixes the decoded instruction, the feature
validator relies on it for the instruction. `MethodEvidenceValid.feature_checked`,
`MethodEvidenceValid.scalar_checked` and `MethodEvidenceValid.indirect_checked` derive the
comparisons these sites skip. Bound call sites, tail call folds with their arguments and blocked
fold sites retain their explicit site checks.
Closed method construction refuses the first reachable hole with its pc and raw opcode.
Dead sites retain their opcode-tagged holes.

`MethodEvidenceValid.modelsAgree` derives runtime call agreement for the whole method.
Closed decoding rules out reachable holes. The feature certificate fixes the mask and code
lengths, and `RuntimeModelsAgree.of_decoded_site` relates each instruction to its catalog entry.
`ParameterHomesValid.of_closed`, `UnsafeCallsValid.of_closed` and `MethodShapeValid.of_closed`
similarly derive the parameter-home, call-no-pop, return-flag, local-initialization and prefix
checks directly from closed decoding instead of re-deciding them per method.
A span
reset must have its matching local address for the decoder to produce an initialization.

Lean derives opaque vector locals from the closed raw body and the reachability mask.
A live call to the exact `Vector128.CreateScalarUnsafe(ulong)` overload selects
unaddressed `Vector128<ulong>` slots in declaration order. Even a dead address
instruction excludes its slot. `OpaqueLocalsValid` independently checks the result against the
emitted code and slot kinds.

Exact scalar matching covers integer literals, wrapping/checked add/subtract/multiply, signed and
unsigned divide/remainder, bitwise operations, shifts, negation, integer comparisons, admitted
integer conversions and all short/long compare-and-branch encodings. Literal ranges and
high-bit-set int64 values, conversion width/signedness/checkedness and exact branch targets cannot
pass by stack effect alone. Type tests keep their `ldtoken`, getter and comparison or branch
instructions; a constant runtime query, such as a hardware feature test, only decides which pcs are live.
A `sizeof` instruction pushes the width of its closed operand. An `Unsafe.SizeOf` call retains
its call instruction and obtains its result from its runtime model.

For a span indexer or pinnable reference, scalar flow checks the same open declaration, closed
signature and external target as the model before classifying the result as a reference. The
readonly declaration requires the `InAttribute` modifier on the by-reference result.

Indirect accesses are matched exactly too. Each integer `ldind` and `stind` must emit the
`ldind` or `stind` of the kind its opcode names, which `Instruction.ofRaw?` decodes, and so must
each `newarr`, `ldlen`, integer `ldelem.*` and `stelem.*`, typed `ldelem` and `stelem`, `ldelema`,
`ldelem.ref` and `stelem.ref`, a handler table's `ldlen`, `ldelem.i` and `ldelem` included. A typed
access or element address takes its element's width from the element shape of the method's checked
layouts. An `ldelema` decodes read-only exactly when `readonly.` precedes it. The prefix
decodes to `nop` at such a site. The scalar check applies `readOnlyPrefixMatches` to every
reachable prefix. A dead `readonly. call` can instead name the rectangular array address
member described under [method body decoding](#method-body-decoding). Object loads,
stores, initializations, copies and sizes decode with their type tokens.
`ObjectOperandsValid` checks the storage shape for each distinct live opcode and operand.
For a struct with span fields it admits `sizeof` and, with exactly one such field, a typed `ldobj`.
A parameter home for a struct with a span field must match the computed size and reserve exactly that field.
For methods with aggregate object instructions, the extractor supplies the named shape fact at
each site in instruction order. `ObjectOperandsValid.of_sites` checks this sequence against the
raw body and proves that it covers every distinct operand.
The scalar validator binds each literal opcode and type to its site. Only a proved decoding
can skip that comparison. A span load requires a direct source of the same span type. A span
reset uses the checked local fold. Block copies and initializations retain the alignment of
their prefix, with an alignment of eight for an unprefixed operation. A reachable `volatile.`
prefix is refused. Every `unaligned.` requires an alignment of 1, 2 or 4 and a legal memory
instruction, even at an unreachable site.

Each `ldfld`, `ldflda` and `stfld` of an instance field of a struct, or of a class that is not
a generic instance, must emit the field instruction of the same opcode over the operand's field
reference, which `Instruction.ofRaw?` decodes, and the step resolves the field's offset and
width from the method's checked layouts (`CIL.Method.fieldShape`). `ldfld` and `stfld` decode
after `unaligned.` to the same instruction as without it, since the model gives a field access no
alignment of its own; `ldflda` after `unaligned.` and any of the three after `volatile.` do not
decode. The scalar check requires a struct field load to read a struct reference or value, a
struct field address or store to go through a reference, and a stored value to suit the field.

Mixed native/int32 operations execute the decoded arithmetic opcode with operand widening.
Native/int64 arithmetic mixtures are rejected. The 64-bit representation interchange at homes
and returns does not justify arithmetic interchange. Native shift counts use their low 32 bits;
the normalization theorem does not establish behavior on arbitrary CLI implementations.
See [runtime assumptions](SOUNDNESS-RUNTIME.md#runtime-assumptions).

### Method body decoding

Each method's evidence holds the bytes the extractor emitted for its body (the header, the code
and its exception section) and a token table. `BodyDecodes` decodes the bytes in the kernel
([BodyDecoding](../CIL/Extraction/BodyDecoding.lean)) and requires the result to equal the
original definition's `maxStack`, `initLocals`, `code` and `handlers`, and checks the definition
and locals against the metadata it carries ([Metadata binding](#metadata-binding)):

- The header is a tiny header or a fat header of three words that sets at most the init-locals
  and more-sections flags. The supplied bytes must be exactly the header, the declared code size
  and the section the header announces.
- The exception section is one small or fat table, padded to four bytes, with at least one
  clause and no section after it. A typed catch takes the class its token has in the checked
  token table, and a finally has a zero operand. Filter, fault and other clause kinds are
  rejected by kind. Every range boundary is an instruction start that follows no prefix, or the
  code end, and becomes an instruction index; each clause has nonempty, disjoint ranges.
- `checkRegions` ([ExceptionRegions](../CIL/Extraction/ExceptionRegions.lean)) requires clauses
  to be disjoint or nested with the inner clause listed first, no `ret`, `jmp` or `tail.`
  inside a region, no `localloc` in a handler, control to enter a region only at the first
  instruction of a protected range and to leave one only by `leave`, `endfinally` only in a
  finally handler, no `leave` out of a finally handler and no instruction falling out of a
  region. In a body without clauses, both the [extractor](../Extractor/ExceptionClauses.cs)
  and the decoder reject any `endfinally` instruction, including one after an unconditional
  return. The check uses decoded opcodes, so an operand byte of `0xDC` is allowed. For a body
  with handlers, the decoder sorts the clause ranges once and counts the instructions once.
  After sorting, it takes linear work in the ranges, instructions and branch targets.
- Every opcode of the ECMA-335 table has one operand encoding. The table is transcribed from the
  standard; `operand_kinds_agree_with_cecil` in `Tests/BodyDecoding.lean` compares it with a
  static list generated once from `Mono.Cecil.Cil.OpCodes`. An unknown opcode byte, a truncated
  operand or a token missing from the table is an error.
- The decoder builds a balanced index from instruction offsets in byte order. Construction takes
  O(n) work for n instructions. Branches, switch targets and exception boundaries share the
  index, with O(log n) comparisons per offset lookup. A branch must land on the first byte of an
  instruction inside the body, and its operand becomes that instruction's index.
  The decoder rejects targets outside the body, inside an instruction or at the instruction
  immediately following a prefix opcode (`unaligned.`, `volatile.`, `tail.`, `constrained.`,
  `no.`, `readonly.`). It applies these checks to unreachable branches too. Decoded code therefore
  satisfies `PrefixEntryFree` over instruction indices (`checkBody_prefixEntryFree`), and so
  does the instantiated code of every method whose evidence is valid
  (`MethodEvidenceValid.prefixEntryFree`). The extractor refuses such a body with the blocker
  "Branch enters the instruction after a prefix".
- Direct raw method construction enforces the same branch-entry rule. Both raw construction
  and method shape evidence check each prefix and its taker, including unreachable sites.
  A legal but unsupported memory access or `no.` sequence requires a hole carrying the
  original opcode at every instruction in the sequence. The feature certificate and the
  live-hole check exclude execution of those sites. This gives no volatile memory semantics
  and disables no runtime check. The [opcode guide](OPCODES.md) lists the combinations.
  A constrained static call requires a static virtual method on an interface. Lean binds that
  claim to the declaring type and method flags in the carried metadata. A tail transfer
  requires matching return types and an adjacent return.
- The operand `RawOperand.arrayAddress` records a non-void primitive element code and a
  rank from 2 through 32. For each token Lean checks the MemberRef name `Address` and
  the exact element and rank of its array TypeSpec. The shape has no explicit sizes
  and at most one zero lower bound per dimension. The instance signature must take
  one Int32 per dimension and return a byref to the same element. Lean rejects a
  definition link, an unused token and any use outside a `readonly. call` pair.
  Prefix validation requires an opcode-tagged hole for each site of that pair.
  This operand supplies no executable array operation.
- A token operand is read from the four bytes in the body, looked up in the table, and must
  belong to a metadata table the opcode accepts. A token has one entry, and a field access names
  a static or instance field as its opcode requires.
- For a C# `static volatile int`, [field binding](../CIL/Extraction/MetadataBinding.lean)
  checks the same-module FieldDef, non-generic owner, name, field index and static flag.
  Only the access mask and static flag may be set. The field signature requires one
  `modreq(System.Runtime.CompilerServices.IsVolatile)` directly on `ELEMENT_TYPE_I4`.
  Its top-level TypeRef must name the exact namespace and type in the bound `System.Runtime`
  AssemblyRef. The [body decoder](../CIL/Extraction/BodyDecoding.lean) requires at least one
  use and checks every use against the decoded bytes. Each must be an `ldsfld` or `stsfld`
  immediately after `volatile.`. Both instructions must remain unreachable holes.

Only the kernel decides `BodyDecodes`: the elaborator's `decide` is refused at once with `failed to reduce`.
Extractions prove it per method as `method{n}_body_validated`, whose `bodyMatches` part uses `cil_body_decodes`:
it runs `decide +kernel` and, when the kernel refutes it, reports the method and either the error the check
raised or the part of the decoded body that differs from the emitted definition. An instruction
mismatch identifies the first differing byte offset, opcode, operand or branch target index by
its zero-based instruction position. A mismatched exception table is reported separately.
The kernel keeps nothing between
declarations, so the lookup tables of the method's own metadata slice are written out as a literal (see below)
and the method's check reads them by name: its cost is its own bytes and tokens times a logarithm of its slice,
whatever the number of methods or rows of the extraction.

In the default flow Lean does not establish that the emitted bytes are the method's body in the
assembly image: System.Reflection.Metadata locates the body in the PE image, and the PE container
stays trusted. The opt-in [deep verification](CLI.md#deep-verification) reconfirms it in the
kernel for assemblies whose digests you state: each body's bytes must be the bytes at the file
offset that the section table gives for the RVA in the image's own MethodDef row for that method.
The carried rows have that RVA column zeroed, so the audit's comparison of a carried row with the
image's masks it. What the tokens, the locals and the method definition mean is checked against the
metadata rows the body carries, as described under [metadata binding](#metadata-binding).

A closed generic instantiation carries the bytes of its open definition, in its own `method{n}Bytes`,
and its own metadata slice, so its component names no other method. A token used at several sites
has one table entry, and the extractor refuses a token whose sites resolve to different operands.
An external call spells its identity as a materialized name at a reachable site and as a literal
at an unreachable one; the kernel decides that the two are equal strings, so one entry serves
both.

### Selected integer field operands

For a reached `Volatile.Read(ref int)` or `Interlocked.CompareExchange(ref int, int, int)`,
[the extractor](../Extractor/AtomicEffects.cs) checks the static MemberRef, its declaring
TypeRef, the `System.Threading` AssemblyRef and the raw signature bytes. The first argument
must come from `ldflda` of a mutable instance field declared by the calling class itself.
An ordinary byref argument or a MemberRef that resolves to the field gives no such evidence.

Lean checks the selected slot against the direct call's metadata and emitted method.
[The scalar check](../CIL/Extraction/Scalars.lean) requires the method body evidence to
authorize a symbolic field. [The body decoder](../CIL/Extraction/BodyDecoding.lean) reads
the four token bytes after opcode `0x7C` and requires a FieldDef on the caller's declaring
type. Only field access flags 0 through 6 are allowed. The signature bytes must be
`06 08` (`FIELD I4`). Static, readonly, literal and modified fields fail these checks.
[Field binding](../CIL/Extraction/MetadataBinding.lean) checks the owner, index, name and
type. [The operand check](../CIL/Extraction/AtomicFields.lean) compares all four and the
instance flag with the emitted `ldflda`.

The operand check walks back from the selected call through the expressions that supply
its remaining arguments. Each expression consumes only values above the field. Neither
the argument expressions nor the call can be a branch target or the start of a protected
range or handler.
The [resumable executor](../CIL/Safety/ResumableImports.lean) checks the direct link and
argument sequence again. It retains the receiver, field and selected operation until that
call. Ordinary execution still refuses a scalar class field address.

The executor checks the receiver's lifetime and class, then reads four initialized bytes.
Compare-exchange additionally requires write access. `retryAt` repeats these checks in
the supplied memory before any handler runs. The
[example handler](../Examples/Monitor/AtomicModel.lean) chooses whether to write and
which value to return. Its proofs concern the supplied responses and establish no CLR
memory ordering. Extraction rejects a reachable CIL `volatile.` prefix.

### Metadata binding

Each method carries its own `method{n}Metadata`, a `MethodMetadata`
([MetadataBytes](../CIL/Extraction/MetadataBytes.lean)): the raw bytes of the table rows and heap
entries that its own tokens, definition, signature and locals reach, with one slice per assembly it
reaches. Each pinned assembly has one small block, `assembly{k}Metadata`, with its table stream header
bytes, the header they decode to (heap sizes and the row count of each present table) and its `Assembly`
row, a function of that assembly alone, so every extraction of it writes the same bytes.
`assembly{k}_identified` proves once per assembly that the bytes decode to the stated header, which every
method's checks then read without decoding it again, and that its `Assembly` row and heap entries name
`assembly{k}Identity`, a `CIL.AssemblyName` of name, version, culture and public key token. The block
states the token, since Lean does not compute SHA-1 here; the row decides whether there is one. A method's
`BodyDecodes` equates the assembly its first slice names with its pin, lists every pinned assembly
(`pinned`, equated with `Extracted.assemblies`) and names the assembly each of its slices carries. Pins,
slices and owners are compared as `AssemblyName` values, so an empty culture and the culture `neutral`,
which display alike, are different assemblies. `assembly{k}Scope` is the display text that type
expressions use as the scope of that assembly's types, and `assembly{k}_scope` proves it is the
assembly's spelling.

Every byte list of this evidence (body bytes, rows, heap entries, header bytes and UTF-8 names) is written
as `CIL.Extraction.fixedBytes count code` ([FixedDigits](../CIL/Extraction/FixedDigits.lean), specified in
[ByteLiterals](../CIL/Extraction/ByteLiterals.lean)): its length
and one number holding the bytes big-endian. The code of a list of at most 256 bytes is one hexadecimal numeral,
and a longer list's code joins numerals of at most 256 bytes with `Nat.lor` and `Nat.shiftLeft`. Elaborating a
numeral costs a few allocations, where a list literal costs a numeral and a constructor per byte; the kernel
computes the list when a check reads it, splitting the code in halves down to words of at most 64 bytes, and the
checks see the same list values.

The checkers append, compare, measure and search byte lists through the recursor forms of
[KernelLists](../CIL/Extraction/KernelLists.lean), which the kernel reduces in fewer steps than the compiled
recursions of the core library. Each form has a theorem that it equals the core function or decides the same
proposition, and compiled code runs the core function. The checker modules open `CIL.Extraction.KernelDecisions`,
whose instances decide `==` and `=` on `List Nat` and `=` on `String` by these forms. `spelled!` interpolates a
string like `s!` and appends its segments from the right, so the kernel visits each segment once; the text is the
same, but a proof by `rfl` over a symbolic part has to follow that association.

### Names tied to bytes by equations

A name the extraction states is a `String`; Lean reads the same name as heap bytes. A decision that
compared them would evaluate the string literal in the kernel, about ten thousand heartbeats for each
character, so the comparison is an equation instead: `spelled?` turns bytes into the string they spell as
well-formed UTF-8 in one pass ([KernelEquation](../CIL/Extraction/KernelEquation.lean)), and the tactic
`cil_kernel_rfl` proves `spelled? bytes = some name` by `Eq.refl`, which the kernel accepts when both sides
reduce to the same term. The tactic adds the proof as an auxiliary lemma first, assigns it only after the
kernel accepts it, and otherwise fails at the goal with both sides. `spelled?` agrees with `bytesOf`, the
bytes of a string literal, so the two kinds of comparison in the checker mean the same. Indices, ranges, flags
and blobs stay kernel decisions. The equations cover the owner and base class names of a method
(`MethodNames.Spell`), the method's own assembly against its pin, and each assembly's identity; the method's
signature string is equated the same way.
The checker and the raw-image audit both require a row to fit in 24 bits before forming its
token. This also applies to simple index columns and to rows computed while walking a table.
A method's evidence is a function of the method and its assemblies and of nothing else in the extraction,
so a verified method's component is reused by every extraction that holds the method. The `RVA` column of every carried `MethodDef` row is zero: where a
body sits in the image moves whenever an earlier body changes length, so no method's evidence may depend
on it. The same holds for `#Strings` and `#Blob` offsets, which move when an earlier name changes length:
the extractor renumbers them, in the rows and the heap keys, to the rank of each carried entry among the
carried entries by bytes (the image's own entry order is a hash or suffix sort that one changed name can
reshuffle), and Lean reads a heap entry only through the offset a row names. (`#US` offsets are named by the body's own `ldstr`
tokens and stay the image's.) The extractor records each body's address as `bodyAddress` in `identity.json`,
outside the Lean evidence, for the strict audit. A slice also holds links, each naming for a token the definition it resolves to, its declaring type,
its `NestedClass` row or its first `GenericParam` row. Lean reads the rows by the widths the header
fixes, decodes strings, blobs and user strings, and decodes the signature blobs
([Signatures](../CIL/Extraction/Signatures.lean)). `MetadataResolution` and `MetadataBinding` then
check what the extractor states. A coded index must have a valid table tag and a row number
that fits in 24 bits. Both readers require each signature to consume its entire blob.

Lean builds the lookup trees for rows, heap entries, links, field counts and generic owners from
`method{n}Metadata`. It stores the result in `method{n}Tables` and the kernel checks that the decoder
produces exactly those trees. The body proof uses that equality through `method{n}_tables_valid`.
Each closed instantiation carries the rows from its own open definition and assembly.

A field access carries the `Field` rows of its owner from the first up to the accessed field, and the
owner's and the next type's `TypeDef` rows; rows carried only to be counted keep their flag bytes and name
no heap entry. Lean finds the owner's first field in the row tree, then visits consecutive rows in
order and counts the instance fields. A gap ends the carried prefix. The total number of instance
fields of a type is recorded only when every field is carried: base classes of a class receiver, the
owner of an instance method, and enums carry their whole field lists.

What `MetadataResolution` and `MetadataBinding` check:

- When a TypeRef selects a carried assembly, Lean compares the name, version, culture and publisher
  token from its AssemblyRef with the individual fields of the defining Assembly row. It makes
  the same comparison at the destination of an ExportedType forwarder. An empty culture and the
  literal bytes of `neutral` both print as `Culture=neutral` and select different identities.
  Enum operands match the four assembly fields of their resolved TypeDef or external TypeRef.
  Closed generic arguments carry the individual fields of the definition or reference scope.
  Nested types print as `Outer/Inner`. Each declaring row retains its namespace and simple name,
  so namespace `A.B` with name `C` differs from namespace `A` with name `B.C`. A type defined
  in a carried slice has the value type, enum (with its integer type), class or interface kind its
  flags and base give. To recognize `System.ValueType`, `System.Enum` or the `System.Object` at
  the end of a class hierarchy, Lean checks the base TypeRef's own AssemblyRef. It must name
  `System.Runtime`, `netstandard`, `mscorlib` or `System.Private.CoreLib` with neutral culture
  and the publisher token for that name. The full reference version is part of the type identity.
  For a carried .NET 11 CoreLib definition, the chain ends at the public, nongeneric, fieldless
  `System.Object` whose `TypeDef` has no base. CoreLib supplies the scope of its own primitive
  signatures. In a method declaration or call signature, an `ELEMENT_TYPE_OBJECT` parameter
  admits an object reference named `System.Object` in that signature's primitive scope.
  For a nongeneric call into another pinned module, Lean checks primitive parameters and
  results against the caller's core assembly in the MemberRef declaration and the callee's
  core assembly in the closed signature.
  The field index counts the instance fields of each class below `System.Object`.
- A reference whose scope has the name of a pinned assembly, at any version, culture or key token,
  needs the pinned assembly's slice among the method's slices; without it the check fails with
  `missingSlice`, so a pinned type or call, or one of another version of a pinned assembly, is
  never read as a platform one.
- Each `.type`, `.field`, `.call`, `.indirectCall` and string operand of the token table is
  checked against its token. The extractor chooses among `primitive`, `atom`, `object`,
  `aggregate` and `enum` for a type, and Lean accepts the choices that name the same scoped type
  with a form its kind allows. An `atom` states a head kind, value, class or interface, and Lean
  accepts it only at the kind the type's definition row or platform definition states. The owner
  of an imported call is matched by scope and name, and a typed import also requires the head its
  export's signature states. An unlinked external call with no import slot names such an opaque
  owner only when its owner is the MemberRef's own TypeRef, in an assembly the extraction neither
  pins nor carries and of which the platform table has no definition. Lean checks the owner's
  scope and name. The unlinked member can only fault if it runs. An ordinary member on this
  owner must be static with the default calling convention. Parameter and result types still
  require definitions, including the types inside arrays and byrefs. An assumed interface
  can appear only as a direct parameter.
  A type missing from an assembly the table does describe is
  refused with `missingPlatformDefinition`. A call site's modified type is named by its Cecil spelling
  (`spelledModified`) and compared with the modifiers Lean reads. A `System.Runtime` primitive has only the `primitive` form: Lean
  selects it by its namespace and name columns and refuses the `System.Runtime` atom of a
  primitive's name (`runtimePrimitiveAtom`). For a closed generic aggregate, the identity must
  match the resolved instance, and every argument must be a primitive value, an enum, a
  value-like named type or another value-like instance whose arguments meet the same rule. Lean rejects an argument it resolves as a class at
  any depth, including when an array or a byref contains the aggregate. For an unpinned platform
  type, Lean trusts the signature's kind marker. A `VALUETYPE` marker can therefore admit a class
  from that assembly as a value argument when the aggregate identity matches. External generic value
  types with their own runtime storage models (`System.Span`, `System.ReadOnlySpan`,
  `System.Runtime.Intrinsics.Vector128`, `System.Runtime.Intrinsics.Vector256` and
  `System.Runtime.Intrinsics.Vector512`) cannot take a raw layout row or an `aggregate` claim;
  external value tuples such as `System.ValueTuple` remain accepted.
  The extractor represents `System.String` as an object when a type reference names the
  supported `System.Runtime` or a definition belongs to the pinned .NET 11
  `System.Private.CoreLib`. It checks the defining assembly's name, version, culture and key
  token. The operand retains that assembly identity. Within that image, the root
  `System.Object` definition has no base type and occupies an object reference on the stack.
  Inside that CoreLib, a top-level integer primitive defined directly over the local
  `System.ValueType` has scalar storage. On the .NET 11.0.0 Windows x64 NativeAOT pack's
  IL-only CoreLib, the signed 32-bit `System.Math.Min` body returns the lesser argument
  and preserves caller memory. [The proof](../Examples/Proofs/CoreLibMin.lean) uses the scalar profile.
  The x64 ReadyToRun CoreLib is outside normal extraction.
  The two-argument `Monitor.Enter` wrapper reads the flag byte before calling either helper.
  When the object overload returns successfully and the byref remains writable, the wrapper
  sets that byte to one. Monitor ownership, the pinned object header and atomic updates are
  outside this wrapper contract. Pointers to the supported integer primitives in the defining
  CoreLib image use allocation-relative references. The four-byte subtraction in the x64
  object-header helper preserves memory and requires the result to stay within its allocation.
  An instance field access needs its owner's definition in a carried slice, which gives the
  field's index. Lean also binds the fields of a platform ``ValueTuple`2`` or ``ValueTuple`3``
  when its generic signature marks the head as a value type and its own `TypeRef` names the supported
  `System.Runtime` assembly with the exact version, culture and public key token.
  The extractor reads the marker on each signature use. Every argument must use primitive
  element codes for integers, booleans or chars of the same storage width
  (1, 2, 4 or 8 bytes, including 8 for native integers).
  The field references must declare `Item1` as `!0`, `Item2` as `!1` and `Item3` as `!2`, or the
  check fails with `operandMismatch`. Any other instance field of an owner outside the
  carried slices, and any other member of the tuple, fails with `unboundInstanceField`.
  A static field access by `ldsfld`, `ldsflda`, `stsfld` or a field `ldtoken` likewise needs its owner's definition in a carried slice and otherwise fails with `unboundStaticField`.
  The two exceptions are admitted only as an `ldsfld` (`platformConstantKind?`): System.Runtime's `BitConverter.IsLittleEndian`, whose owner's platform definition must state the byte order and which the feature check reads as the profile's endianness constant, and System.Runtime's `string.Empty`, whose owner's platform definition must be a class and which decodes to `ldstr ""`.
  Each closed generic instantiation has its own static storage.
  A static field named through such an owner fails with `instantiatedStaticField` except inside a [cached delegate](SOUNDNESS-RUNTIME.md#cached-delegates).
  The decoder must bind the field to its definition and find every use of its token in a complete cache sequence.
  An unused token, an access outside the sequence or a branch or handler into its interior fails the check.
  The descriptor of the static site at an access must name the instruction's field operand as its `field`.
  For ordinary statics, `Method.ofClosed?` reads the descriptor from `RawMethod.staticFields` and checks its owner, field index, type, name and scalar storage.
  It checks a literal against its bytes. An initializer call needs the complete program, where
  `StaticValuesValid` checks that all sites for one storage identity carry the same descriptor,
  including its bytes, initializer, field, scalar signedness, alignment and opaque flag. It executes
  each distinct field's initializer once and compares the result to the descriptor's bytes.
  Calls and constructors share a program with constructor-fixed sites removed.
  The extractor is trusted to identify the single store to that field in its owner's type
  initializer and to record the literal, callee and arguments that produced its value. Lean
  checks the recorded computation. Its link to that store in the pinned type initializer's
  body remains trusted.
  Both `decodedProgram?` and `TranslationValid` require `StaticValuesValid` and
  `StaticIdentitiesValid` for the complete program. A standalone closure must include each
  initializer needed to reproduce its static bytes at the index the descriptor records.
- The decoder records the instruction index and token of each static access whose field a carried
  row defines, and the body must list the same ones (`BodyEvidence.statics`). Over the whole
  program, `StaticIdentitiesValid` requires two static sites to share an identity exactly when
  their tokens name the same `Field` row of the same assembly, so the model's storage keyed by
  identity is one storage per field. Two sorts of the S sites decide it in O(S log S) comparisons,
  and `StaticIdentitiesValid.pairs` states what it guarantees.
  A field's name, index and static flag,
  the generic arguments of a type or method instantiation,
  the full calling-convention byte and parameter and return types before and after generic
  substitution, the definition a member reference resolves to
  in a pinned assembly (its name, its signature and its place in its type's members) and the
  external identity of a call (the scope and Cecil's `result Owner::name(parameters)`) are
  recomputed from the bytes.
  A call to a generic member requires a `MethodSpec` with exactly as many arguments as the
  member declares. A call to a nongeneric member names the member directly.
  An unreachable static generic call can name a member in an assembly with no carried or
  platform definitions. Extraction admits a nongeneric owner, closed integer arguments,
  integer parameters and an integer or void result. Method parameters can stand for the
  integers in the open signature. Lean follows the `MethodSpec` to its `MemberRef` and requires the
  missing `TypeRef` to be that member's owner. It checks the scoped open signature and closed
  integer arguments against the same identity format as a typed contract. The instruction keeps
  a hole and gains no import link. A live call still needs its own model, definition or import.
  At each live modelled call, the runtime model entry also checks the member's open declaration.
  An open declaration distinguishes an owner's `!0` from a method's `!!0` even when both
  instantiate to the same type. The generic vector lane reader must return its method parameter.
  Each Unsafe transfer overload binds the raw target and open declaration to the closed address
  type. The unaligned overloads distinguish a byte reference from a void pointer.
  The entries for Unsafe.As and Unsafe.BitCast bind both method variables. Each resolving site
  must emit its call. The closed parameter of Unsafe.AsRef selects its byref or void-pointer
  declaration and external target. Unsafe.NullRef and Unsafe.IsNullRef each bind their single
  declaration and target. All four reference names check element storage through the indexed
  layouts, and As and AsRef admit only field or vector storage.
- The local variable types are checked against the standalone signature the body header names.
- The method's own identity is checked against four columns of its `MethodDef` row. `Flags` and
  `ImplFlags` must equal the evidence's attributes and implementation flags. The `Signature` blob
  gives the calling convention, generic arity and parameter and return types. `Name`, with the
  signature, gives Cecil's full name of the method, for a generic instance at the type arguments
  its evidence states, and `BodyDecodes` equates it with the evidence's `signature`, the string
  `Extracted.signatures` lists and proofs select the method by. The owner is the `TypeDef` whose
  method range holds the row, and its `GenericParam` rows and the method's give the generic
  parameter counts and flags; a class receiver also checks the class layout facts. A row whose
  flags give it no IL body (abstract, platform invoke, internal call, or a code type other than
  IL) is refused, and so is a runtime-async row (`ImplFlags` 0x2000), whose body returns the
  result its signature states as a task. An `EXPLICITTHIS` method is refused because the model
  requires an implicit receiver outside the parameter list. Instantiation also refuses this
  flag, including for methods decoded directly from raw definitions.
  Each named component of a closed type argument resolves from an exactly pinned definition
  or a scoped platform entry with the required generic arity. An instance receiver or inherited field
  still requires a class chain with a supported layout. Constructed aggregate identities include
  the scope of each argument. A platform `ValueTuple` pair or triple records the primitive assembly
  of every argument, including when the tuple is nested inside another layout. Runtime scalars and
  strings retain their fixed storage.
  The `RVA` and `ParamList` columns are not read.
- Generic parameter counts come from `GenericParam` rows. Lean builds the owner index in linear
  time for rows in coded owner order and sorts out-of-order rows before indexing them.
  An owner's carried rows must form its
  whole zero-based run. An owner with none carried must be shown to have none by its neighbours in
  the table. The first carried row above the
  owner's coded value is row 1 or follows a carried row below it, or the table's last row lies
  below it, or the table is empty. The default check trusts the coded owner order required by
  ECMA-335. Deep verification checks adjacent physical rows in every pinned image under
  `generic-constraints`, independently of the table header's sorted bit and the selection of
  generic declarations. This order check also applies when constraint coverage is partial.
  A method whose signature lacks the GENERIC flag and that has
  no carried run has none, as ECMA-335 requires of its rows. A `TypeDef` or pinned `TypeRef` that
  names a type alone, a class's base, and the declaring type of a `Field` or `MethodDef` token
  used as an operand have no generic parameters, and the head of a generic instance has one per
  argument. A type outside the carried slices has no rows to count.
- A local signature containing a custom modifier fails at the local's index. An external generic
  aggregate with a named argument must include that argument's assembly in the claimed type.
  A remaining limitation affects type names with punctuation other than the runtime primitives.
  The default local check can accept the same atom for a type named `Value` in namespace `N` and a type whose simple name is
  `N.Value` in the empty namespace (#610).
- A table or signature form the checker does not read is an explicit error: tables other than
  those the checker names, general arrays outside the [dead array address
  operand](#method-body-decoding), `typedref`, pinned locals and vararg conventions,
  module references and `AssemblyRef` rows with a public key flag. The supported modifiers are
  `modreq(InAttribute)` on an `in` parameter or a closed `ref readonly` return,
  `modreq(IsExternalInit)` on a `void` return and `modreq(IsVolatile)` on a
  [static integer field used only by unreachable volatile loads and stores](#method-body-decoding).
- A public top-level or nested type can be forwarded through one pinned facade. Lean checks the
  caller's TypeRef name and scope at each level. In the facade, each nested ExportedType must name
  its enclosing export. The outer forwarder names the defining assembly through its AssemblyRef.
  In that image Lean checks every public TypeDef and each NestedClass link against the same name
  chain. File exports and multi-hop forwarding chains remain outside extraction.
- A custom modifier binds its assembly and full name, including the namespace of each nested
  segment. A local nested `TypeDef` requires its enclosing `NestedClass` rows. Each enclosing
  type occupies a nonzero, earlier row in the same `TypeDef` table. A `TypeRef`
  follows its resolution scopes and needs no link to the modifier's definition
  (`modifierNamed` in [MetadataResolution](../CIL/Extraction/MetadataResolution.lean) and the extractor's
  slice collector agree). A type used any other way keeps the link, and a pinned type that does not resolve
  there stops the extraction with `Unresolved pinned type`.

Lean takes on trust that each carried row, heap entry and body is the image's bytes at that position (a wrong
copy cannot be detected without the whole stream; every row must still have the length the header's
widths give, every blob its length prefix and every string one terminating zero), the PE container
where a body sits in the image and the mapping of its address to its bytes, definitions in platform assemblies (so whether a
platform type is a value type, a class or an enum, an enum's underlying type, the field order of
`ValueTuple`, and that `System.Object` declares no instance fields), public key tokens of referenced assemblies,
imported implementation definitions, raw layout content, the layouts import slots select, dispatch catalog
completeness, static data bytes and generic parameter constraints.
The default virtual-call check trusts that the catalog includes every concrete descendant of
the declaring class and faithfully reports each base, method declaration and explicit override.
An omitted override can make the supplied hierarchy select an inherited body. Constrained
dispatch also trusts the interface implementations and inherited slots in the catalog. For an
indirect call, Lean checks the full identity and signature of every listed target. Calling a pointer
whose target is absent from that table faults.
The extractor reads raw layout content, dispatch catalogs, static data bytes and generic parameter
constraints from the metadata of the pinned image, and the default check does not reconfirm them.
[Deep verification](CLI.md#deep-verification) reconfirms them as the `layout-content`,
`dispatch-catalogs`, `static-data` and `generic-constraints` facts, or reports each one it does
not cover as not covered.
For a generic contract import, Lean reconstructs the open definition key from the caller's
metadata, encodes its bytes in uppercase hexadecimal and checks the closed arguments and
signature. Lean does not recompute the implementation and interface digests, the hashed part of a generic
import identity; they belong to the deployment record.
The import slot carries the contract closure digest separately. The verifier hashes the audited
canonical closure and compares it with that digest. For supported static generic calls, the
deep audit also checks the producer's MethodDef and the selected export against the slot.
[Deep verification](CLI.md#deep-verification) reconfirms each body at its RVA and each carried
row and heap entry, under one numbering of the `#Strings` and `#Blob` offsets per heap and with
MethodDef RVAs zeroed, together with each block's assembly identity, its key token, which Lean
computes with SHA-1 from the image's public key, and the core-library AssemblyRef a slice names;
the links, `#GUID` heap, `Module` table and the RVAs of MethodDefs outside the evidence are not
part of that check. The `member-links` check resolves each carried MemberRef link from the images
to the definition it names, by parent type, name, kind and signature. The audit also
reconfirms the initial bytes of RVA fields by checking the physical field signature, class size,
packing and mapped file range. When supplied with the matching platform images, it resolves
`System.Object` through the core AssemblyRef and any forwarding rows, checks the publisher token
against each platform image's public key, and checks that every field the root class declares is
static. For each selected `System.ValueTuple<T1,T2>` or `System.ValueTuple<T1,T2,T3>` layout, the
audit follows its own scoped TypeRef and forwarding chain. It checks the defining TypeDef's
generic parameters and the names and signatures of its instance fields in physical declaration
order.
For `public-key-tokens`, Lean compares each carried AssemblyRef token with the physical row and
checks the referenced assembly's name, version, culture and token against its Assembly row.
Lean derives a signed assembly's token from its full public key. A missing source or target
image leaves the fact `not covered`.
For supported explicit and sequential structs without interfaces, the audit
compares the entire raw layout with the defining TypeDef, ClassLayout, Field and FieldLayout
rows. It checks instance field signatures and order, packing, declared size and explicit offsets.
For an enum field, it reads the integer storage from the physical enum definition. For a
nongeneric struct field, it follows the signature token to its definition and requires exactly
one layout with that assembly and those enclosing namespace and name columns. The selected
layout index must match the field. Every row of the same catalog is checked in turn.
The audit supports one `InlineArrayAttribute` and one `IsReadOnlyAttribute` per struct.
For each, Lean follows the CustomAttribute row through MemberRef and TypeRef to the exact
System.Runtime AssemblyRef and checks the instance constructor signature. The inline array
constructor takes one Int32. Its positive value must match the emitted repeat count.
The readonly marker takes no parameters. Its blob must contain exactly the prolog and a
zero count of named arguments. Duplicate markers and malformed payloads fail the audit
even when an unrelated attribute on the struct leaves coverage partial.
The same field and layout checks apply with or without the marker. This covers physical
layout only and makes no claim about writes to fields. An attribute from another assembly
or runtime version, or any other type attribute, leaves the layout uncovered.
For `imported-layouts`, the audit compares each selected layout with the physical fields
of the image pinned under the recorded implementation digest. Each slot numbers its own
selected layouts. A missing implementation pin leaves this fact `not covered`. A struct
that implements interfaces can be checked in its [published form](#typed-import-metadata).
For a supported generic selection, Lean reads the GenericParam and GenericParamConstraint
rows of each MethodDef and its declaring TypeDef. It resolves the constraint identities,
including the primitive arguments of a closed local interface, and compares the InterfaceImpl
rows of concrete value-type arguments against the extraction's layout declarations. A closed
struct with primitive arguments also binds its parameter flags and constraints to its TypeDef.
A type parameter in an implemented interface takes the argument at its physical VAR ordinal.
For each external type selected in a method's platform table, Lean follows the scoped
definition and checks its flags, base and the ordinals of its generic parameters. The
platform-kind theorem binds these checks to each certified method's metadata environment.
For enums, Lean checks the physical TypeDef and its instance field `value__` against the
storage code from the certified method environment. A nested enum is identified by its
enclosing TypeDefs. An external enum may reach its definition through several forwarding
assemblies. Each must be supplied for complete coverage.
For local virtual class slots, Lean follows each physical TypeDef parent,
including abstract intermediates, and checks the MethodDefs and signatures of every descendant.
For `castclass` and `isinst` with a supported local TypeDef operand, Lean checks the opcode and
token at the instruction's byte offset in its MethodDef body. The scoped target name and its
catalog declaration must match that physical TypeDef. Lean reads the namespace and simple
name separately at each level, including each enclosing TypeDef of a nested class.
A managed-reference signature must match the physical element type and its byref marker.
It compares the complete declarations of each method's catalog and validates each reachable
target table against the physical hierarchy. For an explicit implementation of a direct local
interface slot, the MethodImpl row must name the implementing class and two local MethodDefs
with matching nongeneric instance signatures. The catalog records the interface and the exact
declaration token. A class outside the selected hierarchy may implement an external interface
when its body MethodDef belongs to that class.
Primitive slot signatures use the image's core assembly identity, including its version and
public key token. An implicit numeric signature can use the unique recognized core AssemblyRef
even when the module has no System.Object TypeRef. A competing core identity or a core name
with the wrong publisher leaves the signature uncovered. The result can be void.
A System.Runtime string parameter, result or byref
element carries its string reference type.
For a generic method, Lean checks the signature's generic flag and arity, its byrefs and the
position of each method type parameter. It reconstructs the owning GenericParam rows in
ordinal order, with their flags and GenericParamConstraint rows. For a constraint such as
`IScale<Box<IScale<U, int>>, T>`, Lean checks the outer interface and the physical definition
and arity of each inner class or interface.
Each TypeRef follows its AssemblyRef and any ExportedType forwarders to the defining image.
The constraint keeps the scope its TypeRef names, so a forwarded `System.Numerics.IBinaryInteger<T>` is System.Runtime's interface.
Method parameter indices and primitive element types come from the TypeSpec in argument order.
A missing image or a nested constructed value type leaves the catalog uncovered.
Each selected method uses the physical image matching its own assembly identity. A single
extraction can use class tests and local virtual slots in several assemblies. At a foreign class test,
Lean reads the TypeRef and its enclosing TypeRefs from the caller, checks the full AssemblyRef
identity, and locates the top-level or nested TypeDef in the pinned destination. For a forwarded
class, Lean checks the outer ExportedType and its destination AssemblyRef. Each nested export
must name the same enclosing export and class as the caller's reference. When more than one
image is pinned, each selected hierarchy must belong to a non-core image. Each TypeDef has a distinct graph index within the supplied
modules. Lean resolves a foreign base through the defining or forwarding AssemblyRef. It
checks all parent chains for cycles and each file table for additional metadata modules. For
every concrete descendant of a selected slot it checks the target index, the body MethodDef
and its assembly-qualified owner. Omitting a foreign override conflicts with the physical
target table. The translation certificate also checks that every catalog assembly is pinned.
Constrained calls, interface dispatch, virtual slots named by external MemberRefs, unsupported
override forms, additional metadata modules and unsupported signatures leave this fact uncovered.
For each pinned assembly, the audit checks its AssemblyRefs against the supplied targets' names, versions, cultures and publisher tokens.
It derives the token from the full definition key.
It also compares each carried AssemblyRef token with the physical row in its source assembly.
A bound constructor can carry an unpinned System.Runtime facade.
For an unpinned source the audit checks only the physical row, and a missing source image leaves the fact uncovered.
For scalar static generic calls on top-level classes with primitive type arguments, supply both the caller and the producer images.
Lean reads the call operand, follows its MethodSpec, MemberRef, TypeRef and AssemblyRef, and requires a unique matching MethodDef in the producer.
Each selected export in the pinned contracts sidecar must match the imported slot and the independently audited declaration closure.
Every slot must have a physical call site.
Missing images, unsupported signatures and ambiguous targets leave `import-identities` uncovered.
`check` hashes each assembly and regenerates the extraction.
### Folded instruction patterns

A fold applies only to its recognized raw sequence with checked entry edges. Different compiler
output can lose admission without invalidating a theorem over an already admitted program.

| Pattern | Required binding | Limit |
| --- | --- | --- |
| Local address passed to a span constructor | `ldloca` or `ldloca.s`, then `conv.u`, one `int32` length loaded from a constant, argument or local, and `newobj` bound to the exact `Span<T>(void*, int)` or `ReadOnlySpan<T>(void*, int)` constructor. No branch may enter at `conv.u`. | Only `conv.u` emits `nop`. The address remains a frame-owned reference. Numeric addresses and the in-place `call .ctor` form of this sequence remain unsupported. |
| Closed `typeof` equality/inequality calls, reference `ceq` and comparison branches | Exact type handles, runtime helper identities, substituted types, result and selected target; all encoded targets validated and no branch into the interior | Forwarding/scoped identity ambiguities, decorated names and arbitrary runtime `System.Type` use remain unsupported. Reference comparison relies on [CoreCLR runtime type equality](https://github.com/dotnet/runtime/blob/v11.0.0/src/libraries/System.Private.CoreLib/src/System/Type.cs) and [GetTypeFromHandle](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/System.Private.CoreLib/src/System/Type.CoreCLR.cs). |
| `throw new E(...)` | An allowlisted constructor takes literal or null arguments. The [two-string argument exception patterns](OPCODES.md#throws) also admit a literal message and a live parameter name load. Scalar flow checks the declared string type and excludes the receiver. `ArgumentException(string)` also takes the immediate result of the compiled interpolation below. The constructor must immediately precede `throw`. No branch may enter after the first instruction of the combined sequence. | The fold preserves the exception type and throw site. It models no exception object, constructor effects or exhaustion from constructing the exception. An interpolated message still allocates its string. A protected throw is refused. A construction bound to its CoreLib constructor runs that constructor. |
| Compiled interpolated string `$"...{v}..."` | The sequence starts with `ldloca h`, two `ldc.i4` instructions and a call to System.Runtime's `DefaultInterpolatedStringHandler..ctor(int, int)`. The counts must match the UTF-16 literal length and number of holes. Each `ldloca h` that follows begins a literal segment (`ldstr` and `AppendLiteral(string)`), a hole (`AppendFormatted<T>(T)` on a constant, argument or different local) or the final `ToStringAndClear()` call. `T` must be `char` or a signed or unsigned 8-, 16-, 32- or 64-bit integer. Scalar flow checks that each load supplies the stack width of `T`. The decoder requires at least one hole, binds every call token and rejects branches into the interior. | Handler instructions emit `nop`. Each formatted value is pushed as itself and popped at the next handler address, so argument and local checks still see its load. In a bound caller that constructs `ArgumentException(string)`, each handler call names and links CoreLib's MethodDef and emits the same instructions. `ToStringAndClear` emits `newString`, a fresh `System.String` object without characters, which is refused under an explicit heap budget. The handler's code is not run, so the message text is not modelled. Formatting a negative signed value reads the current culture, which [the runtime premises](SOUNDNESS-RUNTIME.md) assume runs no user code. The handler local holds an object slot, and no live instruction outside a fold may load, store or address it. |
| Cached lambda delegate before `string.Create` | The cache load, `dup`, `brtrue` to the call, `pop`, singleton load, `ldftn`, delegate constructor, `dup` and store to the same cache precede `string.Create` over that delegate type. Both fields belong to the lambda's class. The non-virtual instance target never reads its receiver. No branch or handler enters the interior. | Lean checks the window and the receiver rule. Lean trusts the extractor to check that every cache access in the module uses this window with the same lambda and singleton, and that only the class's unobservable static constructor stores the singleton ([cached delegates](SOUNDNESS-RUNTIME.md#cached-delegates)). Other delegate creation and invocation remain unsupported. |
| `throw` | Operand-free opcode and the top object reference. Null raises `System.NullReferenceException`. A live object raises its named exception or, for another class whose lineage includes `System.Exception`, its exact runtime class. | A lineage outside `System.Exception` or an unresolved catch identity is inconclusive. [Typed catch and finally handlers](OPCODES.md#throws) run. The `rethrow` opcode is unsupported. |

The span pointer constructor checks the full extent against the local's allocation.
An element wider than the local or a count that extends beyond it faults with
`outsideAllocation`. Returning the span faults with `expiredLifetime` when the frame retires.
These are checked memory faults. The model does not predict what unsafe CLR code reads
from neighboring or expired storage.

For a recognized exception constructor, the contract identifies the exception type on the throwing
path. A proof can use the same contract in every locale. The kernel theorem
`CIL.Extraction.throwFold_map_literals` allows an arbitrary replacement at each string load and
preserves both the recognized type and the number of argument instructions consumed. Each
translated assembly still binds its own literal operands and requires verification against its
own image digest. For two raw `ldstr` instructions followed by a linked `newobj` and `throw`,
Lean proves the same type outcome when both literals load in well-formed memory, the instance
size is representable and fits any explicit heap budget, and the constructor returns normally. The fresh
object retains its runtime type across the call. With a zero budget, a positive-sized allocation
fails even when both literals load.

A proof can construct entry memory with `CIL.Safety.LiteralImage.initialMemory`, passing the
original methods in its extraction evidence. Ordinary entry assumes global heap availability.
Pass `some heapBytes` to analyze a finite quota. The loader reads the
original `ldstr` operands, interns repeated text once and grants read-only access to each string.
The supplied quota remains available for allocations during execution. For both compiled locales
of `Throws.Percent`, the verifier checks that both original operands load even with zero heap quota.
The audited translation theorem supplies the entry through `Extracted.translation_valid.entry`.
For a closed package without an external exception constructor or a folded throw, the entry
uses the certified methods and loads literals from the original method evidence. On
`.net11WinX64`, Lean binds one live `newobj` in a single-method extraction to one of seven
constructors: `ArgumentOutOfRangeException(string, string)`,
`ArgumentOutOfRangeException(string, object, string)`, `ArgumentException(string)`,
`ArgumentException(string, string)`, `ArgumentException(string, string, Exception)`,
`InvalidOperationException(string)` and `InvalidOperationException(string, Exception)`. Lean and the extractor select the overload by its
owner and exact parameter types. Lean resolves the original MemberRef through
the facade, checks the MethodDef and signature, and decodes the caller and every CoreLib method
the constructor reaches with a non-null message. `Extracted.managedPackage` derives the
executable table from the original body, metadata and flow inputs. For a single caller,
`Extracted.boundPackage` is that package as a literal, and the kernel checks
`boundPackage_eq : managedPackage = some boundPackage`. `Extracted.program` contains the caller
and those runtime bodies. The public translation certificate binds exactly
that table and its separate managed declarations. The package checks every method against the
same table, pins, layouts and platform, including their scalar and feature flow, static storage
and call targets.

Constructor binding checks the result and parameter types of managed function pointers in the
caller's metadata. A pointer taking and returning `int` permits binding. A `ValueTuple<int, int>`
in either position requires its layout and keeps the construction folded.

When the constructor reads a default message from `System.SR` for a null
message, the final slot declares that physical getter. Lean checks its body bytes and signature
and supplies no return-value fact for that declaration. Such a constructor is admitted only when
the loads directly before `newobj` make the message a string literal on every path: `ldstr` for
the range constructors and `InvalidOperationException(string)`, and `ldstr; ldnull` for
`InvalidOperationException(string, Exception)`, with no branch into
`newobj` or into a load after the first. A non-null message bypasses the getter.
The `ArgumentException` constructors read no resource, so their message may be null or computed.
`ArgumentOutOfRangeException(string)` calls its getter on every path, since its argument is the
parameter name, so it has no binding. Open packages and constructors without a checked runtime
binding produce `none` at this entry.

An extraction with no imports of several methods, or of one method with other calls, binds each
method's constructions of these overloads under the same literal-message rule, where a
construction need not be the method's only call. Different methods, and different constructions in
one method, may use different overloads. Lean rebinds each caller with
`ConstructorImage.bindCaller?`, which links each construction to its own overload's constructor
among the CoreLib definitions placed once after the local methods, and adds the getter
declarations to `managedDeclarations`. Each appended row passes `ManagedPackage.rowValid` against
the callable table, and a bound caller's body is checked against the source pins with CoreLib
appended.

Each overload has its own facade and CoreLib dependency slices, which Lean defines. A bound caller
carries the slices of the overloads it constructs, merged into one slice for each assembly.
[`mergeSlices?`](../CIL/Extraction/SliceMerge.lean) keeps one copy of an item both slices hold. It
returns nothing when they give one metadata token, heap key or link source different contents, or
when they name different assemblies, and the caller then has no binding. `merge?_mem` proves that a
merged slice holds exactly the rows, heap entries and links of both, and `merge?_keyed` that each
token, heap key and link source still names one item, so a token keeps the row it had in the slice
it came from. The extractor names only the overloads and the program slots of their constructors.
Lean rejects an extraction whose slot names another constructor.

The dependency slices define the System.Runtime types that the constructors' owners and parameters
name. All constructions of a method keep their fold when its metadata names another System.Runtime
type, with the two exceptions below. Lean reads the storage kind of a pinned type from its immediate
base, so they also keep it when the method names a pinned type whose immediate base is a
System.Runtime class other than `System.Object`: an enum, a struct, or a class that derives directly
from a class such as `System.Exception` or `System.Attribute`. The slices of a bound base call define
`System.Exception`, so that base is allowed beside one. The slices forward no primitive type, so the
constructions also keep their fold when an operand names one, as `newarr System.Int32` does, or calls
a member of a primitive or of `System.Object`.

The slices of `ArgumentException(string)` also define `DefaultInterpolatedStringHandler` and the
constructor, `AppendLiteral`, `AppendFormatted<T>` and `ToStringAndClear` that the interpolation
fold admits, so an interpolated message keeps its binding. Lean resolves each handler call through
the facade to its CoreLib MethodDef and checks the signature. It does not run the handler's code.
The fold allocates the message, and the constructor stores that reference in the exception it
builds. An interpolation that does not match the fold, or one in a method that does not construct
`ArgumentException(string)`, prevents the binding.

A bound caller may call `ArgumentNullException.ThrowIfNull(object, string)`. Its merged slices then
hold the facade's forwarder and CoreLib's rows for that method. Lean resolves the call's MemberRef
through them to the CoreLib MethodDef and checks the name and signature. The call keeps its
System.Runtime operand and runs as the [argument guard](SOUNDNESS-RUNTIME.md#argument-guards), so
CoreLib's body for it is not extracted.

The same package binds the base call `call System.Exception::.ctor(string)` in a constructor of a
pinned class that derives directly from `System.Exception`. Its message needs no literal, since
that constructor reads no resource. The constructor's body gains the facade slice and CoreLib's
`Exception(string)` rows, which hold `System.Exception` with all of its fields and
`System.Object`, and the call is linked `.direct` to that physical constructor, the first of the
four CoreLib rows `ExceptionMessageCtor`, `ExceptionCtor`, `ObjectCtor` and `SetHResult`. The
runtime slices follow any pinned references the constructor already uses. Their declaring-type
links name the resulting slice positions. The caller and each pinned reference resolve their
own references to types in the carried facade, including a library helper's `System.Object` base.
The decoder checks the external call and reads its token at the original instruction boundary.
The linked body must decode with that same token at the same site. This checks instance field
indices against the inherited fields from the carried rows, as
[Class instances](SOUNDNESS-RUNTIME.md#class-instances) describes.

`Extracted.translation_valid.invoke target fuel args budget` starts from empty caller storage
and reports binding, image loading and execution separately. The pinned .NET 11.0.0 Windows
x64 CoreLib SHA-256 is `7b82f62a60e1673863813dd78af931a775be0630570a377cffa9e8cb9cb7abab`.
The facade SHA-256 is `fa44e6e28f385224ff981086d9ca7aad2c9f49ee4de0152913eff60cb4e25416`.
Direct calls to `Safety.invoke Extracted.program` use the supplied caller memory. The package
entry prepares that memory for the original string loads.

For the pinned .NET 11 Windows x64 body of `Throws.Percent(uint)`, Lean checks the original
caller and the CoreLib constructor methods reached on the throwing path. Starting from empty
memory, the loader interns both strings. Inputs through 100 return with the initial memory for
ordinary execution and every finite heap quota. For each larger input, ordinary execution
throws `ArgumentOutOfRangeException`. A finite quota below 128 bytes reports the modeled
allocation failure at `newobj`. At image entry, the decoded method satisfies `RaisesCLR` for
`ArgumentOutOfRangeException` on an input above 100 exactly when the quota is at least 128
bytes. Allocation failure settles the modeled run at every sufficient fuel. The quota measures
modeled allocation capacity. The proof works for arbitrary representable literal texts, including
equal texts. Inputs through 100 also return with every caller memory untouched in the bare
interpreter.
The [deep verification](CLI.md#deep-verification) body and metadata claims include the declared resource getter.
These claims require both the runtime facade and the defining CoreLib image alongside the caller's assembly.
Verification reports them as reconfirmed only after joint kernel replay and theorem audit.

An in-place span constructor runs as a runtime-model call on a span home.
`ObjectOperandsValid` requires its receiver to be the address of a local or parameter of the
constructed type followed by one local or argument load, `ldnull` or int32 constant per
parameter, at most three, with no branch to an argument or the call. It requires a span
`initobj` to directly follow the address of a local or parameter of its type with no branch to
it.

The [compiler corpus](COMPILER-COVERAGE.md) checks admission changes, not compiler correctness or
every possible folded pattern. The runtime-call inventory does not count these folds.
[OPCODES](OPCODES.md) records the admitted forms. Lean checks token operands against the carried
rows and signatures. Default verification trusts the positions of those bytes in the pinned image,
the platform definitions used during resolution, static-data contents and runtime-helper behavior.

## Negative evidence

Direct Lean mutations exercise validators independently of hashes/regeneration: scalar meanings,
stack kinds/joins, layouts, homes, generic substitution, pruning, call slots and folds. Positive
controls establish that fixtures reach the intended obligation. See
[validation](VALIDATION-COVERAGE.md). Wrong-addition is refuted by `MethodContract.Refuted` at a
concrete input; bounds/lifetime examples use `invoke_fault_refutes_success`, which
takes only a definite fault. A failed positive proof, fuel exhaustion or an `unsupported` fault
alone is not a semantic counterexample.

## Caller proofs and published library contracts

Ordinary caller theorems are conditional:
`forall linked, Links Extracted.program linked -> Extracted.ImportsHold linked -> claim linked`.
Canonical predicates and scoped identity/profile pins bind assumptions to selected interfaces.
Deployment must supply the exact implementation bytes and an implementation satisfying those
contracts. A false or unsatisfiable imported contract can make a caller theorem vacuous.

[Resuming an imported call](CONTRACT-INTERFACES.md#resuming-an-imported-call) checks a
scenario under supplied responses, not whether the implementation satisfies the contract.
The handler chooses the returned memory and cannot supply an exception object for a typed catch.

[Scheduling resumable executions](CONTRACT-INTERFACES.md#scheduling-resumable-executions)
exposes choices only at those imports. `Schedule.enabled_iff` characterizes the choices
that can advance. `Schedule.step_preserves` proves that other workers retain their
continuations and results. `Schedule.replay_recorded` reproduces a successful replay from
its initial snapshot and recorded choices. These guarantees concern the supplied model.
They establish no shared-heap memory ordering, fairness or progress on the CLR.

Every supplied interface module is kernel-replayed. The canonical contract-closure audit includes
definition values, theorem/inductive types, constructors and computational recursor rules. It
rejects custom axioms, sorry, unsafe/partial declarations, free variables and missing opaque
values. Normalization removes binder names/metadata, normalizes universe binders and stops at
pinned framework/toolchain identities.

Ordinary caller verification accepts the implementation-to-contract assertion from published
certification; it does not reprove the implementation. Sidecar/DLL hashes identify bytes, not
publisher authenticity. Theorem/statement digests are provenance records. An
[assumed](CONTRACT-INTERFACES.md#assumed-contracts) certification has no theorem or statement:
the publisher's `assumption` text is the only evidence that the implementation meets the contract. `--force-full-verify`
rechecks reachable proof bundles and composes them with the caller. Those sources execute Lean
elaborator code with verifier privileges; untrusted bundles need isolated, read-only, network-free
execution. See [full verification](FULL_VERIFICATION.md).

For each imported library, full verification checks the entry contract after linking its
dependencies and proves that every callee belongs to that closed program. The
[`composed` theorem](../CIL/Safety/Linking.lean) transfers these contracts to the caller's
import slots. The linked entry returns the same values and memory as the separately
checked library. On an exceptional exit the exception object and instruction stay the
same. Relocation maps the originating method to its linked index, including for faults
pending in finally handlers.

For [local method contracts](CONTRACT-INTERFACES.md#assumed-contracts-of-the-extracted-assemblys-methods),
the gate matches each slot to a separate verified entry proof. The gate relies on the
extractor's import list to establish that all callees of a program with no slots belong to
that program, as `CIL.Safety.Closed` requires. This includes calls inside typed catches and
finally clauses. The extractor rejects filter and fault clauses. The comparison of method
identities, contracts, profiles and pinned inputs is trusted. The caller's own certificate
retains its assumptions, even when every slot matches and the gate reports `verified-composed`.

An assumed interface contract binds a slot with no implementation, pin or certification: the
slot is flagged `interfaceDispatch`, and only a `callvirt` of an instance member with the slot's
exact identity, signature and receiver arity may use it, after the call's receiver null check
(`validateInterfaceCallWith`, `BodyImports.checked_call_has_link`); any other slot admits only a
`call`. The declaring assembly is never read, so neither its interface kind nor any
implementation is checked. The audit rebuilds the premise with these slots after the published
ones and requires each contract to be a `MethodContract`; its closure has no recorded digest.
Reports list the assumption under `interfaceContracts`, and contract export and forced full
verification reject an extraction that has one.

Initialization premises are bound by assembly, type and profile, checked against extraction and
propagated through dependencies into reports. They identify assumptions; they are not evidence
that a CLR initializer ran. Constructor-derived exported field values and forced-full
initialization premises are unsupported. Reference-only authoring checks do not issue deployment
certificates.

## Pinned referenced assemblies

An extraction may include bodies and layouts from each `--reference` assembly. Those DLLs are
trusted inputs on the same terms as the selected one; no other assembly can contribute code.

- `Extracted.assemblies` lists every pinned identity, the selected assembly first, and each
  `MethodEvidence` carries the identity of the assembly its body came from. Hashes and MVIDs
  are not in the certificate, so `Extracted.lean` depends on the extracted program alone.
- `TranslationValid` requires `AttributionValid`: the assembly whose slice holds each body's
  owner `TypeDef` row is the body's pin, compared as an `AssemblyName`, so a body attributed
  to the wrong assembly fails the kernel check ([tests](../Tests/AssemblyPins.lean)). Distinct
  pins and a complete `assemblies` list are extractor output that `check` regenerates; they are
  not a Lean obligation.
- Lean cannot hash bytes. `identity.json` records each assembly's identity, MVID and SHA-256;
  `check`, and so `verify`, rehashes the selected and every referenced DLL against it and
  regenerates the certificate, so a substituted DLL or a changed recorded hash is rejected
  before the proof is compiled.
- A reference that contributes only layouts appears in `Extracted.assemblies`, the manifest and
  the hash recheck, but not in `TranslationValid`;
  its layouts are bound by their assembly-qualified identities in the layout evidence.
- A closed generic struct of a referenced assembly is laid out from its defining module, and
  its `RawLayout.generic` evidence names that module's scope as the owner constructor;
  `genericLayoutValid` rederives the layout identity from the owner and every scoped argument,
  so an owner moved to another assembly fails `LayoutsValid`
  ([test](../Tests/MultiAssemblyGenerics.cs)). Specialized generic methods and static methods
  of generic classes keep their definition's module, so `AttributionValid` binds them to their
  defining pin.
- A reference built for an earlier .NET, such as a package compiled for `net10.0`, names the
  framework at that version. An `AssemblyRef` row naming System.Runtime, System.Private.CoreLib,
  System.Memory or System.Runtime.Intrinsics with that assembly's key token, a neutral culture
  and an earlier major version is read as the .NET 11 assembly, as the runtime binds it
  (`boundVersion`); the extractor reads the row the same way, so its primitives, value-type bases
  and platform types are the platform's ([test](../Tests/MultiAssembly.cs)).

Resolution never searches directories. A pinned full name resolves to its pinned module, the
four framework public-key tokens resolve to the runtime's trusted platform list as runtime
models, and anything else fails. An [initialization assumption](CLI.md#initialization-assumptions)
on a referenced type binds the declaring assembly's full identity. The extractor reads a static
readonly value's initializer from that same pinned module. A `calli` in a referenced body and
a method signature shared by two pinned assemblies are rejected.
Constrained dispatch reads metadata from the selected assembly and the pinned
references only, so a struct may implement an interface of another pinned assembly. The rule's
invariant is catalog completeness: the receiver's interface list is closed under inheritance and
every entry is present, so no unseen override can be more specific than the selected body, and
every entry comes from hashed bytes `check` replays. In Lean each dispatch catalog entry names the
pin its metadata came from and resolution reads only entries whose pin scopes their type; the
selected program method must carry the target's token and scoped owner, so `AttributionValid`
binds its body to a pin as well. An interface of an unpinned assembly fails resolution.

## Typed import metadata

`LayoutProjectionValid` and `ImportedLayoutsValid` bind closed generic identities and admitted
byref aggregate layouts: raw catalog, selected entries, nested reindexing, computed layouts,
uniqueness and signature coverage. Extraction also compares the pinned DLL metadata. These checks
do not verify Cecil or remove runtime assumptions. See [typed imports](TYPED-IMPORTS.md).

[`publishedForm`](../CIL/Extraction/LayoutProjection.lean) removes the implementation's
interface list from each exported layout. With every selected implementation pinned, deep
verification checks the entire selected row against the physical layout in that form.
[`ImportedLayoutsChecked.physical`](../StrictBinding/ImportedLayouts.lean) requires an empty
interface list, so a checked import supplies no interface evidence to
[`genericConstraintValidWith`](../CIL/Extraction/Layout.lean). A direct `layout-content`
check leaves a struct with interfaces uncovered.

The extractor selects imported layout definitions and assigns layout indices using the assembly,
namespace and simple name of each enclosing type and the type itself. Generic arguments are part
of the lookup. For a nominal aggregate operand, Lean checks the layout index against the program's
raw layout table and checks each namespace and simple name against the resolved metadata columns.
For a constructed type, Lean also checks the constructor's name columns and the ordered arguments
against the resolved signature. Each nested argument retains its assembly scope and name columns or
its primitive element code. Extraction rejects ambiguous display names before emitting the table.

For a generic signature without a layout index, the checker reads the definition's namespace and
simple name at each nesting level. A call on a constructed class or value type must match those
columns, the assembly scope and the ordered type arguments at its MemberRef. An indexed generic
layout must also name its own physical declaration as its value-type constructor.

An imported aggregate local sizes caller frame storage from the same pinned metadata that byref
contracts already trust; it adds a consumer and no trusted source. `ImportedLocalLayoutsBound`
requires every caller layout entry whose identity a slot publishes to equal that slot's selected
layout, nested indices bound by identity, with the same computed layout, for every such slot.
Extraction admits such a local only when its whole closure is published and one bound typed call
carries it, so the kernel link is never vacuous for an admitted local.

## Reference observations

Truth tests and equality check formation/lifetime without reading bytes or granting authority.
Same-allocation equality uses offsets. Different-allocation interiors are distinct; comparisons
involving end pointers across allocations are unsupported because adjacent addresses may coincide.
The four element-displacement overloads of each of `Unsafe.Add` and `Subtract` and the two
byte-displacement overloads of each of `AddByteOffset` and `SubtractByteOffset` keep their
calls. The closed address and displacement types select one overload. Its open signature and
external MemberRef must match that same overload. The runtime model reads the element shape
from the indexed layouts, including for byte offsets. At a live `Unsafe.ByteOffset<T>` call, the decoder checks the external target, the generic
declaration, both closed reference parameters, the native result and the checked size of `T`.
The site requires the original call. Pointer difference and unsigned ordering require a single
live allocation and assume a contiguous, non-wrapping runtime address interval.
Native displacement arithmetic retains provenance and
readonly restrictions; no ordering between allocation bases is inferred.

Object `ldnull` has a distinct scalar-flow kind. The certificate admits it in truth tests, in
identity comparisons with class instance references, and as a local, argument, call parameter or
return value whose type is a class instance, a supported array or a typed handler table. It is
also admitted as the value of a class-typed field or of a reference-array element. It is never
admitted in a numeric or managed-reference slot, and its comparison with a managed reference is
rejected. The raw literal, comparison operation and branch target remain exactly checked.

An ordinary `ldstr` emits a string literal with exactly its own text, typed as an object.
Inside a folded throw or interpolation, the load emits `nop`.
The only other literal comes from an `ldsfld` of System.Runtime's `string.Empty`.
It emits `""` and carries no static field evidence.

Each argument guard keeps its call. The runtime table binds the open declaration and external
identity to the closed owner, member and parameter types. The type argument determines integer
width and signedness. The scalar certificate requires an object reference for the null guard.
A primitive `CompareTo(T)` keeps its call the same way; its owner determines width and
signedness, and the scalar certificate requires a managed reference for the receiver.

## Exception documentation lint

`lint-exceptions` reports structural potential sites. XML prose is untrusted and not independently
bound to the DLL build. A missing site does not establish exception impossibility. Lint checks no
proof, changes no precondition and issues no verification receipt.
