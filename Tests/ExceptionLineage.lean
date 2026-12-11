import Tests.MetadataBuilder
import Tests.Support.FixtureAssembly
import CIL.Runtime.Net11WinX64.RangeMethods

/-!
# A user exception class over the pinned CoreLib `System.Exception`

A class of the extracted assembly that derives from `System.Exception` names its base through a
`TypeRef` to CoreLib. With the CoreLib slice carried and the reference linked to its `TypeDef`,
the class chain follows the link into the slice and ends at the carried `System.Object`: no
trusted root beyond the checked one is needed, and the inherited instance fields are counted
from the slice's `Field` rows. The pinned slice is the one the bound `Exception(string)`
constructor already carries.
-/

namespace Tests.ExceptionLineage

open CIL CIL.Extraction Tests.MetadataBuilder

/-- The `T` assembly: `T.ReaderException` derives from `System.Exception`, named through a
    reference to CoreLib that the link resolves to `exception` in slice 1. -/
private def userWorld (exception : Nat) : Step Nat := do
  let coreName ← string "System.Private.CoreLib"
  let exceptionName ← string "Exception"
  let systemName ← string "System"
  let moduleName ← string "<Module>"
  let readerName ← string "ReaderException"
  let publicKeyToken ← blob [0x7C, 0xEC, 0x85, 0xD7, 0xBE, 0xA7, 0x79, 0x8E]
  let _ ← row Table.assemblyRef [11, 0, 0, 0, 0, publicKeyToken, coreName, 0, 0]
  let exceptionRef ← row Table.typeRef [1 * 4 + 2, exceptionName, systemName]
  let _ ← row Table.typeDef [0, moduleName, 0, 0, 1, 1]
  let reader ← row Table.typeDef [0x100001, readerName, 0,
    (exceptionRef - 0x01000000) * 4 + 1, 1, 1]
  link linkDefinition exceptionRef 1 exception
  return reader

/-- A carried CoreLib with `System.Object` and `System.Exception`, which owns two fields. -/
private def coreWorld : Step Unit := do
  let space ← string "System"
  let objectName ← string "Object"
  let exceptionName ← string "Exception"
  let fieldName ← string "_message"
  let otherName ← string "_HResult"
  let fieldType ← blob [0x06, 0x08]
  let _ ← row Table.typeDef [1, objectName, space, 0, 1, 1]
  let _ ← row Table.typeDef [0x100001, exceptionName, space, 4, 1, 1]
  let _ ← row Table.field [1, fieldName, fieldType]
  let _ ← row Table.field [1, otherName, fieldType]

/-- The user slice beside `core`, indexed as CoreLib, and the user class's token. -/
private def lineage (core : MetadataSlice) (exception : Nat) :
    Except MetadataError (List (Nat × Nat) × Nat) := do
  let (user, reader) := build (userWorld exception) (bytesOf "T")
  let own := user.indexWith (← user.tables) (Tests.unsignedAssembly name!"T")
  let env := MetadataEnv.ofSlices [own, core.indexWith (← core.tables) coreLibraryAssembly]
  let chain ← env.classChain resolveFuel 0 reader
  return (chain, ← env.chainFieldCount chain)

/-- Through a synthetic CoreLib the chain is `Exception` alone, holding its two fields. -/
theorem synthetic_exception_lineage :
    lineage (build coreWorld (bytesOf "System.Private.CoreLib") 11).1 0x02000002 =
      .ok ([(1, 0x02000002)], 2) := by rfl
#print axioms synthetic_exception_lineage

/-- Through the pinned CoreLib slice of the bound `Exception(string)` constructor, the chain is
    `System.Exception` with the fourteen instance fields its definition declares. -/
set_option maxRecDepth 65536 in
theorem pinned_exception_lineage :
    lineage CIL.Runtime.Net11WinX64.Core.ExceptionMessageCtor.rows.own 0x02000090 =
      .ok ([(1, 0x02000090)], 14) := by rfl
#print axioms pinned_exception_lineage

end Tests.ExceptionLineage
