import CIL.Runtime.Net11WinX64.RangeConstructor

/-!
# Merging metadata slices

A caller that constructs exceptions through several overloads carries one facade slice and one
CoreLib slice merged from those of each overload. These tests merge the slices of the
`ArgumentOutOfRangeException(string, string)` constructor with those of the `ThrowIfNull` guard, and
change one of them so that a token, heap key or link source names two different items. A merge that
kept either item would let a token resolve to a row its own slice never held, so each change must
leave no merged slice.
-/

namespace Tests.SliceMerge

open CIL CIL.Extraction CIL.Runtime.Net11WinX64

/-- Replace the item under `key` in a list of keyed bytes. -/
private def replace (key : Nat) (bytes : List Nat) (items : List (Nat × List Nat)) :
    List (Nat × List Nat) :=
  items.map fun item => if item.1 == key then (key, bytes) else item

/-- Whether the constructor's slices merge with the guard's after a change to both guard slices. -/
private def merges (change : MetadataSlice → MetadataSlice) : Bool :=
  (mergeSlices? rangeDependencies (nullGuardDependencies.map change)).isSome

/-- `System.ArgumentException`, a CoreLib TypeDef row that both dependencies carry. -/
private def sharedType := 33554673

/-- The heap keys of `System`: 4 in the CoreLib slices and 8 in the facade slices. -/
private def systemKeys := [4, 8]

/-- The unchanged slices merge, in either order, to one slice set with the same rows and links, and
merging a dependency with itself changes nothing. -/
theorem merged :
    merges id = true ∧
    mergeSlices? rangeDependencies nullGuardDependencies =
      mergeSlices? nullGuardDependencies rangeDependencies ∧
    mergeSlices? rangeDependencies rangeDependencies = some rangeDependencies := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms merged

/-- The merged CoreLib slice holds both dependencies' links and carries a shared row once. -/
theorem mergedContents :
    (mergeSlices? rangeDependencies nullGuardDependencies).map (·.map fun slice =>
      (slice.links.length, (slice.rows.filter (·.1 == sharedType)).length)) =
        some [(0, 0), (2, 1)] := by
  cil_kernel_rfl
#print axioms mergedContents

/-- A row, a name or a signature that differs under a shared key, and a slice of another assembly or
with another core library, have no merged slice. -/
theorem conflictsRefused :
    merges (fun slice => { slice with rows := replace sharedType (List.replicate 18 0) slice.rows })
      = false ∧
    merges (fun slice => { slice with
      strings := systemKeys.foldl (fun items key => replace key [0x53, 0] items) slice.strings })
      = false ∧
    merges (fun slice => { slice with blobs := replace 1 [0] slice.blobs }) = false ∧
    merges (fun slice => { slice with assembly := facadeAssembly }) = false ∧
    merges (fun slice => { slice with corlib := slice.corlib + 1 }) = false ∧
    (mergeSlices? rangeDependencies nullGuardDependencies.tail).isNone := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cil_kernel_rfl
#print axioms conflictsRefused

/-- A slice whose link gives the same source another target or another assembly has no merged slice
with the original. -/
theorem changedLinksRefused :
    let merges := fun change : MetadataLink → MetadataLink =>
      (mergeSlices? rangeDependencies (rangeDependencies.map fun slice =>
        { slice with links := slice.links.map change })).isSome
    merges id = true ∧
    merges (fun link => { link with target := link.target + 1 }) = false ∧
    merges (fun link => { link with slice := link.slice - 1 }) = false := by
  refine ⟨?_, ?_, ?_⟩ <;> cil_kernel_rfl
#print axioms changedLinksRefused

end Tests.SliceMerge
