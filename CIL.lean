-- Keep this order: it sets the order in which simp lemmas and instances from different
-- modules are tried in every consumer, so regrouping could change proof behaviour.

-- Reference semantics, feature profiles and extraction metadata
import CIL.CodeSuffix
import CIL.ExecutionLemmas
import CIL.Features
import CIL.Identity
import CIL.ExceptionType
import CIL.Imports
import CIL.InstructionEquations
import CIL.Extraction.TemplateCode
import CIL.Instructions
import CIL.Layout
import CIL.LiteralDisplay
import CIL.Memory
import CIL.MemoryLemmas
import CIL.MethodBinding
import CIL.MethodIdentity
import CIL.StructuralLabels
import CIL.DebugNames
import CIL.ProfileEquivalence
-- Hardware intrinsics
import CIL.SIMD.AVX
import CIL.SIMD.AVX2
import CIL.SIMD.AVX512
import CIL.SIMD.AVX512DQ
import CIL.SIMD.AdvSimd
import CIL.SIMD.ArmBase
import CIL.SIMD.Availability
import CIL.SIMD.BMI1
import CIL.SIMD.BMI2
import CIL.SIMD.Evaluation256Lemmas
import CIL.SIMD.EvaluationLemmas
import CIL.SIMD.Intrinsics
import CIL.SIMD.LaneCarry
import CIL.SIMD.PackedLanes
import CIL.SIMD.SSE
import CIL.SIMD.Vector
import CIL.SIMD.VectorLemmas
import CIL.SIMD.X86Base
-- Checked interpreter: memory safety, contracts, composition and linking
import CIL.Safety.AccessAlignment
import CIL.Safety.AccessBelow
import CIL.Safety.AccessRequirements
import CIL.Safety.AccessSlices
import CIL.Safety.AllocationExtension
import CIL.Safety.AggregateHomeValues
import CIL.Safety.AggregateLocals
import CIL.Safety.ValueBitCasts
import CIL.Safety.ByteEncoding
import CIL.Safety.ByteRoundTrip
import CIL.Safety.BufferContents
import CIL.Safety.CallComposition
import CIL.Safety.Calling
import CIL.Safety.CallingTransport
import CIL.Safety.CallingFields
import CIL.Safety.CallSegments
import CIL.Safety.Certificate
import CIL.Safety.CertifiedContract
import CIL.Safety.CodeAt
import CIL.Safety.ConfinedSnapshots
import CIL.Safety.ConstructComposition
import CIL.Safety.ConstructContract
import CIL.Safety.ConstructSetup
import CIL.Safety.DecodedSegment
import CIL.Safety.DecodedSummary
import CIL.Safety.ModelledCalls
import CIL.Safety.Equations
import CIL.Safety.Execution
import CIL.Safety.ExecutionTrace
import CIL.Safety.HandlerSteps
import CIL.Safety.FinallySteps
import CIL.Safety.Unwinding
import CIL.Safety.ExecutionAllocations
import CIL.Safety.ExecutionFrameOwnership
import CIL.Safety.ExecutionInvariants
import CIL.Safety.ExecutionLifetime
import CIL.Safety.ExecutionPrefixes
import CIL.Safety.ExecutionStaticWorld
import CIL.Safety.Forwarders
import CIL.Safety.FrameAllocations
import CIL.Safety.FrameLemmas
import CIL.Safety.FrameMemoryBelow
import CIL.Safety.FrameOwnership
import CIL.Safety.FrameProgress
import CIL.Safety.FrameSetupLemmas
import CIL.Safety.FrameStaticWorld
import CIL.Safety.Frames
import CIL.Safety.FuelLemmas
import CIL.Safety.HomeProgress
import CIL.Safety.ImmutableMemory
import CIL.Safety.InstructionMemory
import CIL.Safety.HeapObjects
import CIL.Safety.LiteralImage
import CIL.Safety.HeapObjectFacts
import CIL.Safety.ClassCatalog
import CIL.Safety.ObjectFraming
import CIL.Safety.ObjectFields
import CIL.Safety.ReferenceSegments
import CIL.Safety.ReferenceArrayElements
import CIL.Safety.InstructionMemoryLemmas
import CIL.Safety.LiveState
import CIL.Safety.LocalReferences
import CIL.Safety.Memory
import CIL.Safety.MemoryBelow
import CIL.Safety.MemoryLemmas
import CIL.Safety.MethodContract
import CIL.Safety.OutcomeContract
import CIL.Safety.RuntimeExceptions
import CIL.Safety.Imports
import CIL.Safety.ResumableImports
import CIL.Safety.ResumableContracts
import CIL.Safety.Linking
import CIL.Safety.ProgramClosure
import CIL.Safety.StepFlow
import CIL.Safety.RegionRun
import CIL.Safety.ResumableSchedules
import CIL.Safety.LocalSnapshots
import CIL.Safety.LocalSnapshotSteps
import CIL.Safety.RunCut
import CIL.Safety.MissingFacts
import CIL.Safety.ModelledCalls
import CIL.Safety.NullAccess
import CIL.Safety.NullAccessLemmas
import CIL.Safety.NumericHomes
import CIL.Safety.NumericLocalLoad
import CIL.Safety.NumericLocalStore
import CIL.Safety.NumericLocals
import CIL.Safety.ProfileCertificate
import CIL.Safety.ProfileContract
import CIL.Safety.ProfileEquivalence
import CIL.Safety.SpanFields
import CIL.Safety.SpanFieldLemmas
import CIL.Safety.SpanFieldConfinement
import CIL.Safety.SpanFieldLoads
import CIL.Safety.StructHomes
import CIL.Safety.Relocation
import CIL.Safety.RelocationAddress
import CIL.Safety.RelocationExecution
import CIL.Safety.ReturnArity
import CIL.Safety.ReturnMemory
import CIL.Safety.ReturnReferences
import CIL.Safety.RunningPrefixes
import CIL.Safety.SpanContents
import CIL.Safety.StaticInitialization
import CIL.Safety.StaticInstructionWorld
import CIL.Safety.StaticLifetime
import CIL.Safety.StaticMemory
import CIL.Safety.StaticBindings
import CIL.Safety.StaticMemoryBelow
import CIL.Safety.StaticMemoryLemmas
import CIL.Safety.StaticReferences
import CIL.Safety.StaticSpanAlignment
import CIL.Safety.StackLimitPreservation
import CIL.Safety.StaticWorld
import CIL.Safety.StepAttribute
import CIL.Safety.StepComposition
import CIL.Safety.ValueSteps
import CIL.Safety.MemorySteps
import CIL.Safety.ObjectSteps
import CIL.Safety.InstructionSteps
import CIL.Safety.StepLiveState
import CIL.Safety.StepLocalReferences
import CIL.Safety.UnknownHomes
import CIL.Safety.WordFootprint
import CIL.Safety.WordHomes
import CIL.Safety.WordMemory
import CIL.Safety.WordSnapshots
import CIL.Safety.IndexedWriteLemmas
import CIL.Safety.WriteEffects
import CIL.Safety.TypedCopy
import CIL.Safety.AggregateFields
-- Mixed: symbolic execution, verification, extraction checks, interfaces, later results
import CIL.Semantics
import CIL.StepEquations
import CIL.SymbolicExecution
import CIL.Safety.SymbolicExecution
import CIL.Safety.MissingFacts
import CIL.Safety.LoopAutomation
import CIL.Safety.LoopContract
import CIL.Safety.LoopOutcome
import CIL.Safety.LoopObligations
import CIL.Safety.SpanWrites
import CIL.Safety.ArrayContents
import CIL.Safety.ArrayPoolContracts
import CIL.Safety.ArrayResultContracts
import CIL.Safety.PoolFrames
import CIL.Types
import CIL.VectorMemory
import CIL.VectorMemoryLemmas
import CIL.Verification
import CIL.WideMultiply
import CIL.Safety.WideMultiply
import CIL.Safety.TupleDivision
import CIL.Extraction.LayoutProjection
import CIL.Extraction.Translation
import CIL.Extraction.DecodedMethod
import CIL.Extraction.Prefixes
import CIL.Extraction.DecodedDefinition
import CIL.Safety.MemoryEquivalence
import CIL.Safety.FrameEquivalence
import CIL.Safety.ExecutionEquivalence
import CIL.Interface.Closure
import CIL.Safety.StaticLinking
import CIL.Interface.FullTransfer
import CIL.SIMD.UnspecifiedLanes

import CIL.Safety.IntrinsicExecution
import CIL.Safety.Segment
import CIL.Safety.RuntimeTypeSegment
import CIL.Safety.SegmentLocals
import CIL.Safety.SegmentContract
import CIL.Safety.LocalCalls
import CIL.Safety.EntryBinding
import CIL.Runtime.EntryContract
import CIL.Extraction.GateComparison
import CIL.Safety.FixtureMemory

/-!
# LeanCIL

The root of the `CIL` library; importing `CIL` brings in every module listed above.
Method-embedding tactics and transports (`CIL.Embedding.Tactic`, `CIL.Safety.Embedding.*`),
loop scaffolding (`CIL.Safety.LoopScaffold`), the observer (`CIL.Observe`) and allocation-renaming
proofs (`CIL.Safety.AllocationRefinement`) are opt-in: import them explicitly when a proof uses
them.

* `CIL.Types`, `CIL.Instructions`, `CIL.Layout` and `CIL.Memory`: values, opcodes, aggregate
  layouts and byte memory.
* `CIL.Identity`: metadata names, user strings, assemblies, type identities, primitive types and
  type kinds as values whose equality the kernel decides on codes, with `name!` and `str!`
  literals.
* `CIL.ExceptionType`: the .NET exceptions the model raises, as a closed enumeration whose
  members stand for distinct type identities.
* `CIL.Semantics`: the shared single-instruction evaluator (`CIL.step`). Checked execution
  delegates value-only instructions to it; `CIL.SymbolicExecution` supplies shared simp sets.
* `CIL.Features`, `CIL.SIMD.*` and `CIL.ProfileEquivalence`: hardware feature profiles, the
  intrinsic semantics, and when a result does not depend on the profile.
* `CIL.Safety.*`: the checked interpreter (`CIL.Safety.invoke`) over allocation-aware memory,
  with its invariants and certificates, method contracts, linking, and the stepping tactics
  of `CIL.Safety.SymbolicExecution`. State memory-safety claims against this interpreter.
* `CIL.Verification`: total-correctness specifications over the checked interpreter.
* `CIL.Embedding.*`, `CIL.Extraction.*`, `CIL.Imports`, `CIL.Interface.*` and the method
  identity and binding modules: what ties a proof to an extracted assembly, namely body
  embeddings, translation and layout checks, import slots and published contract interfaces.

`docs/PROOFS.md` explains how to write proofs and `docs/SOUNDNESS.md` what is trusted.
-/
