import Extracted
import CIL.Runtime.ProgramEntry

/-! The metadata slices that `ItemPool.Return` carries. Its two exception constructions use
overloads with different dependency slices, and its `ThrowIfNull` call resolves through the same
facade and CoreLib slices. These theorems change a row or a link of the merged slices and require
the caller's checks to refuse the result. -/

namespace ReturnSlices
open CIL CIL.Extraction CIL.Runtime.Net11WinX64

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

/-- The CoreLib tokens of `ArgumentNullException.ThrowIfNull(object, string)` and its type. -/
private def guardDefinition := 100666611
private def guardType := 33554674

/-- The caller's own slice, then the facade and CoreLib slices. -/
private def coreSlice := 2

/-- Whether the caller's evidence passes its checks after a change to its carried slices. -/
private def accepts (change : List MetadataSlice → List MetadataSlice := id) : Bool :=
  match Extracted.methodEvidence[0]? with
  | none => false
  | some item =>
    let metadata := { item.body.metadata with others := change item.body.metadata.others }
    ManagedPackage.rowValid Extracted.environment Extracted.assemblies
      Extracted.platformDefinitions Extracted.callableMethods
      ({ item with body := { item.body with metadata } }, Extracted.method0)

/-- Change the rows of every carried slice. -/
private def rows (change : Nat × List Nat → Nat × List Nat) (slices : List MetadataSlice) :
    List MetadataSlice :=
  slices.map fun slice => { slice with rows := slice.rows.map change }

/-- Change the links of every carried slice. -/
private def links (change : List MetadataLink → List MetadataLink) (slices : List MetadataSlice) :
    List MetadataSlice :=
  slices.map fun slice => { slice with links := change slice.links }

/-- Whether a link of the caller's own slice names the CoreLib definition `definition`. -/
private def resolved (definition : Nat) : Bool :=
  (Extracted.method0Body.metadata.slices.take 1).any fun own =>
    own.links.any fun link => link.slice == coreSlice && link.target == definition

/-- The caller's links resolve both constructors and the guard to their CoreLib definitions. -/
theorem definitions_resolved :
    [Core.ArgumentCtor.definition.token, Core.InvalidOperationMessageCtor.definition.token,
      guardDefinition].all resolved = true := by
  cil_kernel_rfl
#print axioms definitions_resolved

/-- Whether an operand calls a method outside the program by name. -/
private def callsExternal : RawOperand → Bool
  | .call site => match site.target with
    | .external _ => true
    | _ => false
  | _ => false

/-- The guard's call names its System.Runtime type and links to no method of the program, so the
runtime model still evaluates it. -/
theorem guard_modelled :
    Extracted.method0Original.code[2]?.map (fun instruction => callsExternal instruction.operand)
      = some true ∧
    Extracted.method0.links.find? (·.1 == 2) = none := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms guard_modelled

/-- The checks accept the merged slices. They refuse a guard definition without a declaring type or
with another one, a guard with another signature, a renamed guard type and a constructor declared
by another type. -/
theorem tampered :
    accepts = true ∧
    accepts (links (·.filter (·.source != guardDefinition))) = false ∧
    accepts (links (·.map fun link =>
      if link.source == guardDefinition then { link with target := guardType + 1 } else link))
      = false ∧
    accepts (rows fun (token, bytes) =>
      (token, if token == guardDefinition then bytes.set 12 1 else bytes)) = false ∧
    accepts (rows fun (token, bytes) =>
      (token, if token == guardType then bytes.set 4 8 else bytes)) = false ∧
    accepts (links (·.map fun link =>
      if link.source == Core.ArgumentCtor.definition.token
        then { link with target := guardType } else link)) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cil_kernel_rfl
#print axioms tampered

/-- The image holds both overloads. An image without one of them does not bind the caller. -/
theorem bound :
    let binds := fun overloads => (ConstructorImage.of? overloads).bind fun image =>
      image.bindCaller? 5 Extracted.method0SourceBody Extracted.method0SourceOriginal [9, 15]
    let foreign := (.argument, [messageParameter, messageParameter])
    let idle := (.invalidOperation, [messageParameter])
    (binds [foreign, idle]).isSome = true ∧ (binds [idle, foreign]).isSome = true ∧
      (binds [foreign]).isSome = false ∧ (binds [idle]).isSome = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cil_kernel_rfl
#print axioms bound

theorem correctness : type_of% definitions_resolved ∧ type_of% guard_modelled ∧ type_of% tampered ∧
    type_of% bound :=
  ⟨definitions_resolved, guard_modelled, tampered, bound⟩
#print axioms correctness

end ReturnSlices
