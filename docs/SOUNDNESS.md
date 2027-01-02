# Soundness boundary

A verified theorem holds for the extracted program in LeanCIL's formal semantics, under
exactly the theorem's hypotheses. It does not prove that those hypotheses hold in a deployment,
that the specification expresses the intended requirement, or that the CLR implements the model.
A concrete-input theorem is not a universal method contract.

Use the [guarantee and operation tables](SOUNDNESS-BOUNDARIES.md) to find the responsible
definitions, the checks they perform and the assumptions that remain.

## Trusted components and deployment assumptions

| Component or assumption | Trusted claim | Evidence and limits |
| --- | --- | --- |
| Lean kernel and foundations | Lean 4.37.1 checks proof terms correctly; admitted foundational axioms are `propext`, `Quot.sound` and `Classical.choice` (native-evaluation tactics such as `bv_decide` are rejected when they emit native trust axioms). | [Theorem audit](SOUNDNESS-VERIFICATION.md#theorem-audit); [toolchain pin](../lean-toolchain) |
| CIL and memory semantics | The definitions correspond to the admitted CLR behavior. This correspondence is reviewed; it is not proved against a CLR implementation. | [Execution guarantees](SOUNDNESS-EXECUTION.md#definitions-and-proved-properties); [checked execution](../CIL/Safety/Execution.lean); [specification baseline](SOUNDNESS-SPEC.md) |
| Metadata decoding and extraction | Mono.Cecil and System.Reflection.Metadata read the metadata tables and locate each method body in the PE image. The extractor copies the table rows and heap entries each method uses, with the address column of each `MethodDef` row zeroed, and the bytes of each body, into the extraction. Lean decodes the body and those rows and checks every token operand, local type and the method's own definition against them, including names, scopes, signatures, generic arguments, field indices and resolution into pinned references, so Cecil's reading of a body's header and instructions needs no trust. A name the extraction states as a string (the owner and base classes of a method) is tied to the bytes it was read from by an equation the kernel closes with `cil_kernel_rfl`, each pin and slice is the `AssemblyName` its `Assembly` row and heap entries name, compared by name, version, culture and key token, and a type is a struct, enum or class by its base type's own reference to the core library. A reference into a pinned assembly, or into another version of one, whose slice the evidence does not carry is refused, and so is a method whose row says it has no IL body. Every admitted method equals the Lean decoder's result for its closed body, including its frame and links. Certification requires a decoding rule for every reachable instruction. Default verification trusts the extractor to locate each body, row and heap entry in the pinned PE image. It also trusts the platform definitions used during resolution. The opt-in [deep verification](CLI.md#deep-verification) reconfirms in the kernel, from a SHA-256 digest you state, that each body is the bytes at the place its own MethodDef row gives in the selected assembly and in each pinned reference, and that the copied rows and heap entries of each method are that assembly's, under one numbering of the `#Strings` and `#Blob` offsets per heap and with MethodDef RVAs zeroed, together with the assembly identity, the key token, which Lean computes with SHA-1 from the image's public key, and the core-library AssemblyRef (the links, `#GUID` heap, `Module` table and the RVAs of MethodDefs outside the evidence are not part of that check), and that each carried MemberRef link resolves in the pinned images to the definition it names; it also checks a static RVA field's signature, packing, size and bytes against the field's mapped address in its pinned assembly. When the platform definitions are supplied, the audit also checks that the selected System.Object declares no instance fields and that each selected System.ValueTuple pair or triple declares its items in generic parameter order. With the images of all direct assembly references, the audit also checks their publisher tokens against the keys in those images. For selected enums, the audit follows the declaring scope and any forwarders and checks the underlying integer type against the physical `value__` field. For platform types, the audit follows each scoped definition and checks its CLI kind and generic arity in the defining image. For supported generic selections, Lean checks the physical parameter declarations of each method and its declaring type, and the direct interfaces of concrete value-type layouts. For supported structs, Lean checks field declarations and nested layout indices, offsets, size and packing. For supported local class dispatch, Lean reconstructs the complete virtual slot catalog and checks the selected targets. For class tests, Lean reads the physical operand in the caller and checks the class in its defining image. A foreign TypeRef names that image through its AssemblyRef and identifies each enclosing type for a nested class. Selected methods may have catalogs in several pinned assemblies. The other images must have locally closed parent chains ending at core roots. Other constraint signatures, layouts and dispatch forms, and generic import definitions remain trusted. | [Method body decoding](SOUNDNESS-EVIDENCE.md#method-body-decoding); [deep verification](CLI.md#deep-verification); [Independent translation evidence](SOUNDNESS-EVIDENCE.md#independently-checked-extraction-evidence); [opcode coverage](OPCODES.md) |
| Referenced assemblies | Each `--reference` DLL is a trusted input exactly like the selected assembly: pinned by identity, MVID and SHA-256 in `identity.json`, and read by the same Cecil and extractor code. Lean checks which assembly each body came from and decodes each body, and the metadata rows it uses, from the bytes the extractor read from that assembly; `check` hashes the bytes. The [deep verification](CLI.md#deep-verification) can reconfirm each reference's bodies from a SHA-256 digest you state. | [Pinned referenced assemblies](SOUNDNESS-EVIDENCE.md#pinned-referenced-assemblies); [CLI](CLI.md#extract-from-referenced-assemblies) |
| Runtime helpers and intrinsics | Each admitted external method implements the modeled behavior on the selected runtime and architecture. | [Runtime assumptions](SOUNDNESS-RUNTIME.md#runtime-assumptions); [intrinsic inventory](SIMD.md); [argument guards](SOUNDNESS-RUNTIME.md#argument-guards); [runtime bindings](../Extractor/RuntimeModels.cs) |
| Deployment profile | The actual runtime version, architecture, endianness and feature availability satisfy the selected profile. | [Runtime profiles](RUNTIME-PROFILES.md); [profile validation](../CIL/Features.lean) |
| Initial memory and authority | Caller-supplied allocations, live references, byte contents, initialization and access authority accurately describe reality, and each string literal the caller binds names the object `ldstr` loads for that text. Each caller-supplied `Memory<byte>` or `ReadOnlyMemory<byte>` is backed by an array or is default, so its `Span` is the view the caller binds. | [Argument storage](SOUNDNESS-RUNTIME.md#argument-storage); [memory model](../CIL/Safety/Memory.lean) |
| Class instances | A caller-supplied object reference names one live instance of the runtime type its allocation records, and CLR reference identity is allocation identity: the garbage collector neither merges, splits nor reuses an instance a proof can still observe, and frees an instance only once nothing can reach it. Each field of an instance holds the bytes the model's field layout gives it, at whatever address CoreCLR actually uses, and each class-typed field the instance last stored into it, whatever address the collector moves that instance to, and no other thread reads or writes an instance reachable from the arguments, or one the method creates, during the call. Every caller-supplied object, of an admitted class or one outside the model, records its complete chain of base classes under the extractor's type names. A caller-supplied array of class references records its actual element class, which the covariance check of `stelem.ref` relies on, and each of its elements the reference the CLR holds there; that element class is a class and is never an interface, since only class element types are admitted. A value-array field of a caller-supplied instance holds null or the origin of the whole runtime array: offset 0 of a heap allocation exactly as long as that array of the field's element type. A struct-typed field of a caller-supplied instance holds the origin of its own heap allocation, exactly as long as the struct, whose bytes are the field's bytes in the CLR instance. | [Class instances](SOUNDNESS-RUNTIME.md#class-instances); [struct-typed class fields](SOUNDNESS-RUNTIME.md#struct-typed-class-fields); [arrays of class references](SOUNDNESS-RUNTIME.md#arrays-of-class-references); [value-array fields](SOUNDNESS-RUNTIME.md#value-array-fields); [heap objects](../CIL/Safety/HeapObjects.lean) |
| Resource availability | Ordinary proofs assume global heap availability. Array lengths and representable extents remain subject to local checks. Set `Memory.heapBudget := some bytes` to bound cumulative class-instance and reference-array payload bytes without reclaim. Exceeding this bound reports the model fault `allocationFailure`. A deployment must also provide sufficient stack capacity for the admitted frames. | [Array and runtime limits](SOUNDNESS-RUNTIME.md#runtime-assumptions); [stack allocation](SOUNDNESS-EXECUTION.md#definitions-and-proved-properties) |
| Array pools | Shared-pool bindings and rent outcomes describe the actual pool, capacity, contents and retention decision. Rentals have exclusive borrower access until Return. Fresh logical rental identities do not assert fresh physical storage. | [Array pools](ARRAYPOOL.md) |
| Static initialization | Explicit initialization assumptions hold, and unmodeled code leaves readonly storage unchanged. A constructor that only stores fresh fieldless instances in its own readonly fields has unobservable timing. A singleton getter requires the caller to bind the stored object. For [cached delegates](SOUNDNESS-RUNTIME.md#cached-delegates), Lean trusts the extractor to check every cache access in the module and assumes no outside writer can reach the private cache. | [Static storage](SOUNDNESS-RUNTIME.md#static-storage) and [static evidence](../CIL/Extraction/StaticValues.lean) |
| Verifier and artifact binding | The verifier, filesystem, SHA-256, process execution and toolchain selection bind the checked theorem to the intended input bytes. | [Artifact integrity](SOUNDNESS-VERIFICATION.md#artifact-integrity); [verifier](../scripts/Verification/Verification.cs) |
| Imported contracts | The selected implementation, interface pins and contract hypotheses are the ones used by the caller. An assumed contract has no implementation proof: its publisher's assumption is the only evidence that the implementation meets it. | [Published contracts](SOUNDNESS-EVIDENCE.md#caller-proofs-and-published-library-contracts); [assumed contracts](CONTRACT-INTERFACES.md#assumed-contracts); [full implementation verification](FULL_VERIFICATION.md) |
| Local method contracts | The caller theorem assumes the contract at each local slot. A gate can match separate kernel-checked proofs of closed callees, including those with typed catches or finally clauses. This comparison is trusted and produces no combined kernel certificate. Unmatched assumptions and calls that may dispatch to overrides remain conditional. | [Local method contracts](CONTRACT-INTERFACES.md#assumed-contracts-of-the-extracted-assemblys-methods) |
| External effects | A resumable proof applies to the selected handler. Applying it to a deployed dependency requires that dependency to behave as the handler specifies. A shared contract slot still requires its contract proof. The [lock](CONTRACT-INTERFACES.md#checking-a-c-lock) and [integer field](CONTRACT-INTERFACES.md#reading-and-exchanging-an-integer-field) examples assume serialized handler operations. The caller supplies the schedule and any new memory on retry. These assumptions give no CLR memory ordering guarantee. | [Selecting external effects](CONTRACT-INTERFACES.md#selecting-external-effects) |
| Assumed interface contracts | Every implementation the runtime can select for an interface member with an assumed contract satisfies that contract, each call's result and effect are determined by the receiver, the arguments and the modelled memory, and the member's declaring type is the one the caller's metadata names. Nothing checks these claims: the implementing assembly is never read, and an unsatisfiable contract makes the caller theorem vacuous. | [Assumed interface contracts](CONTRACT-INTERFACES.md#assumed-interface-contracts) |
| Specification | The chosen theorem, quantifiers and preconditions express the property the user needs. | [Writing proofs](PROOFS.md); [contract interfaces](CONTRACT-INTERFACES.md) |

## Verification guarantees

The normal verifier regenerates and checks extraction identity, compiles the proof, replays it
through the kernel, and audits the theorem's dependencies. Unexpected axioms, missing evidence,
failed builds and exhausted proof resources are failures. Hash equality establishes identity,
not semantic correctness. Cached artifacts require independent authenticated provenance.
A certified library that CI reuses is trusted because our own CI produced it and kernel-replayed
every module, and its bytes match the manifest digest that run logged. It is replayed again unless
GitHub metadata shows the producer ran reviewed code: a push on main, or a PR into main that left
the workflow, scripts and build files as its base had them.
A library built in the current run, or downloaded with a release, is replayed.
A [release descriptor](CLI.md#library-cache) derives its authority from the trusted tool
package or a separately trusted pin. Its source and workflow fields identify the producer.
Matching fields and digests alone cannot authenticate a self-described release.

The whole-library cache key identifies build inputs. It does not guarantee reproducible
compiled bytes. Two builds can embed different absolute source paths in their `.olean` files.
Even a generated binder name can differ between otherwise equivalent declarations.
The [library manifest](CONSUMERS.md#compiled-library-identity) binds one build's exact files.
The verifier checks path-bearing bytes just like every other byte.

On a machine with no whole library cached, a single-file proof may be checked against a closure
entry instead: only the framework modules its imports reach, each replayed, under a key and
receipt that name exactly those modules. The certificate records that key and the module list,
the entry holds no other framework source, and nothing but single-file verification reads it;
see [stage progress](CLI.md#stage-progress).

Checked execution tracks allocation identity, lifetime, bounds, permissions, initialization and
alignment. Its successful executions satisfy the proved preservation properties. Named runtime
exceptions are distinct from unsupported instructions, invalid states and fuel exhaustion.
An expected-exception proof cannot use these model failures as its witness. An `unsupported`
fault, such as a hole, marks a run the model does not cover, so the library's refutation lemmas
do not take it as a counterexample either.

A virtual call dispatches over a closed world: its table lists every class of the extraction's
assemblies that derives from the slot's class, each with the body the CLR would select. Lean
re-resolves every entry from the decoded class catalog and checks that no catalog class is missing.
An instance of any other class, such as one loaded from an assembly outside the extraction, is
the model failure `outsideDispatchTable`, so a theorem that concludes a return or a named
exception has ruled such receivers out. No deployment assumption is needed for this premise:
the caller's hypothesis about the receiver's runtime type must exclude them, or the proof fails.
See [virtual dispatch](SOUNDNESS-EXECUTION.md#virtual-dispatch).

Extraction reads compiled CIL; it does not prove that the source compiler preserves a source-level
specification. JIT correctness, hardware correctness, concurrent interference, GC internals and
arbitrary runtime versions remain outside the guarantee. Two known JIT departures affect code that
faults; see [faults in optimized code](SOUNDNESS-RUNTIME.md#faults-in-optimized-code).

## Detailed evidence

The [runtime-call catalog and compiler corpus](COMPILER-COVERAGE.md) make changes to the
admitted API surface and compiler-sensitive patterns visible. Their finite probe domain does
not establish correspondence with the CLR.

- [Specification baseline](SOUNDNESS-SPEC.md): ECMA-335 (2012) plus the tracked augments.
- [Execution and preservation](SOUNDNESS-EXECUTION.md): frames, allocation, embeddings and composition.
- [Runtime and storage](SOUNDNESS-RUNTIME.md): external models, layout and deployment assumptions.
- [Extraction and contracts](SOUNDNESS-EVIDENCE.md): independently checked evidence and imported proofs.
- [Verification and integrity](SOUNDNESS-VERIFICATION.md): kernel audit, authenticated artifacts and reuse.
