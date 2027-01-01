import CIL.Runtime.Net11WinX64.RangeMethods

/-! The physical ArgumentException constructor that takes only a message. It passes any message,
including null, straight to the SystemException constructor and reads no resource. -/

namespace CIL.Runtime.Net11WinX64.Core.ArgumentMessageCtor
open CIL CIL.Extraction
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- Compact metadata for the physical definition and its scoped operands. -/
def rows : MethodMetadata := {
  own := {
    assembly := CoreLib.assembly,
    rows := [(33554576, (fixedBytes 18 0x0120100003000000050000008802A802E505)),
      (33554577, (fixedBytes 18 0x05010000FFFFFFFF000000002402B8021A06)),
      (33554594, (fixedBytes 18 0x0120100004000000050000000000FE021C07)),
      (33554595, (fixedBytes 18 0x09011000FFFFFFFF050000003003FE022507)),
      (33554673, (fixedBytes 18 0x012010000200000005000000A407B603E00C)),
      (33554674, (fixedBytes 18 0x01201000FFFFFFFF05000000C403B703EE0C)),
      (33554921, (fixedBytes 18 0x01201000060000000500000040022F067826)),
      (33554922, (fixedBytes 18 0x01011000FFFFFFFF05000000DC012F067C26)),
      (67109544, (fixedBytes 10 0x0100FFFFFFFFFFFFFFFF)),
      (67109545, (fixedBytes 10 0x0300FFFFFFFFFFFFFFFF)),
      (67109546, (fixedBytes 10 0x0100FFFFFFFFFFFFFFFF)),
      (67109547, (fixedBytes 10 0x2100FFFFFFFFFFFFFFFF)),
      (67109548, (fixedBytes 10 0x0100FFFFFFFFFFFFFFFF)),
      (67109549, (fixedBytes 10 0x0100FFFFFFFFFFFFFFFF)),
      (67109550, (fixedBytes 10 0x0100FFFFFFFFFFFFFFFF)),
      (67109551, (fixedBytes 10 0x0100FFFFFFFFFFFFFFFF)),
      (67109552, (fixedBytes 10 0x0100FFFFFFFFFFFFFFFF)),
      (67109553, (fixedBytes 10 0x0100FFFFFFFFFFFFFFFF)),
      (67109554, (fixedBytes 10 0x0100FFFFFFFFFFFFFFFF)),
      (67109555, (fixedBytes 10 0x2100FFFFFFFFFFFFFFFF)),
      (67109556, (fixedBytes 10 0x2100FFFFFFFFFFFFFFFF)),
      (67109557, (fixedBytes 10 0x0100FFFFFFFFFFFFFFFF)),
      (67109558, (fixedBytes 10 0x5180FFFFFFFFFFFFFFFF)),
      (67109559, (fixedBytes 10 0x5280FFFFFFFFFFFFFFFF)),
      (67109814, (fixedBytes 10 0x2100FFFFFFFFFFFFFFFF)),
      (100664849, (fixedBytes 20 0x000000000000860807000000010000001F0D0000)),
      (100666593, (fixedBytes 20 0x000000000000861801000000020000000A190000)),
      (100673145, (fixedBytes 20 0x00000000000086180100000002000000D33C0000)),
      (704643081, (fixedBytes 12 0x0000180016010000FFFFFFFF)),
      (704643082, (fixedBytes 12 0x000004006A010000FFFFFFFF)),
      (704643224, (fixedBytes 12 0x00002200D0010000FFFFFFFF)),
      (704643225, (fixedBytes 12 0x00000000EE010000FFFFFFFF)),
      (704643422, (fixedBytes 12 0x00001800B4030000FFFFFFFF)),
      (704643423, (fixedBytes 12 0x0000000006040000FFFFFFFF))],
    strings := [(1, (fixedBytes 6 0x2E63746F7200)),
      (2, (fixedBytes 18 0x417267756D656E74457863657074696F6E00)),
      (3, (fixedBytes 10 0x457863657074696F6E00)),
      (4, (fixedBytes 7 0x4F626A65637400)),
      (5, (fixedBytes 7 0x53797374656D00)),
      (6, (fixedBytes 16 0x53797374656D457863657074696F6E00)),
      (7, (fixedBytes 12 0x7365745F48526573756C7400))],
    blobs := [(1, (fixedBytes 5 0x0420010108)),
      (2, (fixedBytes 5 0x042001010E))],
    userStrings := [],
    corlib := 0,
    links := [⟨1, 100664849, 0, 33554576⟩,
      ⟨1, 100666593, 0, 33554673⟩,
      ⟨1, 100673145, 0, 33554921⟩] },
  others := [] }

/-- Constructor body bytes and member operands. -/
def body : BodyEvidence := {
  ArgumentCtor.body with
  bytes := (fixedBytes 20 0x4E0203287926000602205700078028110600062A)
  tokens := { operands := [
    (100673145, .call {
      method := {
        owner := .object coreLibraryScope "System.SystemException",
        name := name!".ctor", hasThis := true,
        genericArity := 0,
        returnType := .void,
        parameters := [.object coreLibraryScope "System.String"],
        methodArguments := [] },
        name := ".ctor",
      target := .managed 100673145, typeArguments := [],
      ownerArgumentCount := 0, parameterCount := 1, returnsValue := false,
      declared := {
        convention := 32,
        returnType := .void,
        parameters := [.object coreLibraryScope "System.String"] } }),
    (100664849, .call {
      method := {
        owner := .object coreLibraryScope "System.Exception",
        name := name!"set_HResult", hasThis := true,
        genericArity := 0,
        returnType := .void,
        parameters := [.atom coreLibraryScope "System.Int32" .valueType],
        methodArguments := [] },
        name := "set_HResult",
      target := .managed 100664849, typeArguments := [],
      ownerArgumentCount := 0, parameterCount := 1, returnsValue := false,
      declared := {
        convention := 32,
        returnType := .void,
        parameters := [.atom coreLibraryScope "System.Int32" .valueType] } })] }
  metadata := rows
  tables := rows.tables.toOption.getD [] }

/-- Physical definition decoded with its own metadata. -/
def definition : RawMethod :=
  let decoded := (do
    let env ← body.environment.mapError BodyError.metadata
    decodeBody env 0 0 body).toOption.getD {
      maxStack := 0, initLocals := false, localSignature := 0, code := [], statics := [] }
  { ArgumentCtor.raw decoded with
    token := 100666593, parameters := [.object coreLibraryScope "System.String"] }

/-- Raw owner, base classes and constructor signature. -/
def names : MethodNames := {
  ArgumentCtor.names with
  signature := bytesOf "System.Void System.ArgumentException::.ctor(System.String)" }

/-- The checked body and signature resolve to this MethodDef. -/
theorem bound : BodyDecodes [⟨coreLibraryAssembly⟩] {} ⟨coreLibraryAssembly⟩
    { body with names } definition []
      "System.Void System.ArgumentException::.ctor(System.String)" :=
  ⟨.cons ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩ .nil, by decide +kernel,
    by cil_kernel_rfl, by decide +kernel, rfl, by cil_kernel_rfl, by cil_kernel_rfl,
    by cil_body_decodes⟩
#print axioms bound

end CIL.Runtime.Net11WinX64.Core.ArgumentMessageCtor
