import CIL.Extraction.ManagedPackage
import CIL.Extraction.SliceMerge
import CIL.Runtime.Net11WinX64.ActualValueCtor
import CIL.Runtime.Net11WinX64.ArgumentMessageCtor
import CIL.Runtime.Net11WinX64.BoundCaller
import CIL.Runtime.Net11WinX64.InnerMethods
import CIL.Runtime.Net11WinX64.MessageCtor

/-! Managed execution of the bound exception constructors in the .NET 11.0.0 Windows x64 runtime:
the two range constructors, the ArgumentException constructors with a message, with a parameter
name and with an inner exception, the InvalidOperationException constructors with a message and with
an inner exception, and the System.Exception constructor with a message called as the base
constructor of a pinned class. A resource getter reached only by a null message is declared in the
slot after the executable methods. -/

namespace CIL.Runtime.Net11WinX64
open CIL.Extraction Core

/-- System.Runtime facade identity, table header and heaps. -/
def facadeAssembly : AssemblyMetadata := {
  publicKeyToken := some 0xb03f5f7f11d50a3a,
  tableHeader := (fixedBytes 56 0x000000000200000A071400008900000000FA01330016C40001000000120000000100000010000000140000000100000002000000BE030000),
  header := .ofCounts 0 [(0, 1), (1, 18), (2, 1), (10, 16), (12, 20),
    (32, 1), (35, 2), (39, 958)],
  assemblyRow := (fixedBytes 22 0x048000000B0000000000000001000000010001000000),
  strings := [(0, (fixedBytes 1 0x00)), (1, (fixedBytes 15 0x53797374656D2E52756E74696D6500))],
  blobs := [(1, (fixedBytes 162 0x80A0002400000480000094000000060200000024000052534131000400000100010007D1FA57C4AED9F0A32E84AA0FAEFD0DE9E8FD6AEC8F87FB03766C834C99921EB23BE79AD9D5DCC1DD9AD236132102900B723CF980957FC4E177108FC607774F29E8320E92EA05ECE4E821C0A5EFE8F1645C4C0C93C1AB99285D622CAA652C1DFAD63D745D6F2DE5F17E5EAF0FC4963D261C8A12436518206DC093344D5AD293))]}

/-- Identity of the System.Runtime facade. -/
def facadeIdentity : AssemblyName := runtimeAssembly

/-- The facade metadata authenticates the System.Runtime identity. -/
theorem facadeIdentified : AssemblyIdentified facadeAssembly facadeIdentity :=
  ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms facadeIdentified

/-- Defining CoreLib assembly for the forwarded constructor. -/
private def coreAssembly := CoreLib.assembly

/-- Identity of the defining CoreLib assembly. -/
def coreIdentity : AssemblyName := coreLibraryAssembly

/-- The definition metadata authenticates the CoreLib identity. -/
theorem coreIdentified : AssemblyIdentified coreAssembly coreIdentity :=
  ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms coreIdentified

/- The heap keys of the dependency slices below follow one numbering per assembly, and a row carries
the key of every name that any of them carries, so slices of one assembly merge by key. -/

/-- Caller-side facade and CoreLib slices for the two-string range constructor. -/
private def rangeMemberDependencies (token : Nat) (methodRow : List Nat) (signatureKey : Nat)
    (signature : List Nat) : List MetadataSlice := [{
      assembly := facadeAssembly,
      rows := [(587202561, (fixedBytes 20 0x0B00000000000000000000000100090000000000)),
        (654311462, (fixedBytes 14 0x0000200000000000030008000500)),
        (654311851, (fixedBytes 14 0x0000200000000000070008000500))],
      strings := [(0, (fixedBytes 1 0x00)),
        (3, (fixedBytes 28 0x417267756D656E744F75744F6652616E6765457863657074696F6E00)),
        (7, (fixedBytes 7 0x4F626A65637400)),
        (8, (fixedBytes 7 0x53797374656D00)),
        (9, (fixedBytes 23 0x53797374656D2E507269766174652E436F72654C696200))],
      blobs := [(1, (fixedBytes 9 0x087CEC85D7BEA7798E))],
      userStrings := [],
      corlib := 1,
      links := []}, {
      assembly := coreAssembly,
      rows := [(33554594, (fixedBytes 18 0x0120100003000000040000000000FE021C07)),
        (33554595, (fixedBytes 18 0x09011000FFFFFFFF040000003003FE022507)),
        (33554673, (fixedBytes 18 0x012010000800000004000000A407B603E00C)),
        (33554675, (fixedBytes 18 0x012010000A00000004000000C403B703F80C)),
        (33554676, (fixedBytes 18 0x01201000FFFFFFFF04000000A407B803130D)),
        (token, methodRow),
        (704643081, (fixedBytes 12 0x0000180016010000FFFFFFFF)),
        (704643082, (fixedBytes 12 0x000004006A010000FFFFFFFF)),
        (704643224, (fixedBytes 12 0x00002200D0010000FFFFFFFF)),
        (704643225, (fixedBytes 12 0x00000000EE010000FFFFFFFF))],
      strings := [(1, (fixedBytes 6 0x2E63746F7200)),
        (3, (fixedBytes 7 0x4F626A65637400)),
        (4, (fixedBytes 7 0x53797374656D00)),
        (8, (fixedBytes 18 0x417267756D656E74457863657074696F6E00)),
        (10, (fixedBytes 28 0x417267756D656E744F75744F6652616E6765457863657074696F6E00))],
      blobs := [(signatureKey, signature)],
      userStrings := [],
      corlib := 0,
      links := [⟨1, token, 2, 33554675⟩]}]

/-- Forwarded MethodDef and signature for the two-string overload. -/
def rangeDependencies := rangeMemberDependencies 100666618
  (fixedBytes 20 0x000000000000861801000000070000002F190000) 7 (fixedBytes 6 0x052002010E0E)

/-- Forwarded MethodDef and signature for the overload with an actual value. -/
private def actualDependencies := rangeMemberDependencies 100666620
  (fixedBytes 20 0x0000000000008618010000000900000033190000) 9 (fixedBytes 7 0x062003010E1C0E)

/-- Forwarders and MethodDef for the argument constructor carrying an inner exception. -/
private def argumentInnerDependencies : List MetadataSlice := [{
    assembly := facadeAssembly,
    rows := [(587202561, (fixedBytes 20 0x0B00000000000000000000000100090000000000)),
      (654311460, (fixedBytes 14 0x0000200000000000010008000500)),
      (654311620, (fixedBytes 14 0x0000200000000000050008000500)),
      (654311851, (fixedBytes 14 0x0000200000000000070008000500))],
    strings := [(0, (fixedBytes 1 0x00)),
      (1, (fixedBytes 18 0x417267756D656E74457863657074696F6E00)),
      (5, (fixedBytes 10 0x457863657074696F6E00)),
      (7, (fixedBytes 7 0x4F626A65637400)),
      (8, (fixedBytes 7 0x53797374656D00)),
      (9, (fixedBytes 23 0x53797374656D2E507269766174652E436F72654C696200))],
    blobs := [(1, (fixedBytes 9 0x087CEC85D7BEA7798E))],
    userStrings := [],
    corlib := 1,
    links := [] }, {
    assembly := CoreLib.assembly,
    rows := [(33554576, (fixedBytes 18 0x0120100002000000040000008802A802E505)),
      (33554577, (fixedBytes 18 0x05010000FFFFFFFF000000002402B8021A06)),
      (33554594, (fixedBytes 18 0x0120100003000000040000000000FE021C07)),
      (33554595, (fixedBytes 18 0x09011000FFFFFFFF040000003003FE022507)),
      (33554673, (fixedBytes 18 0x012010000800000004000000A407B603E00C)),
      (33554674, (fixedBytes 18 0x012010000900000004000000C403B703EE0C)),
      (33554921, (fixedBytes 18 0x012010000E0000000400000040022F067826)),
      (100666595, (fixedBytes 20 0x0000000000008618010000000B0000000D190000)),
      (704643081, (fixedBytes 12 0x0000180016010000FFFFFFFF)),
      (704643082, (fixedBytes 12 0x000004006A010000FFFFFFFF)),
      (704643224, (fixedBytes 12 0x00002200D0010000FFFFFFFF)),
      (704643225, (fixedBytes 12 0x00000000EE010000FFFFFFFF))],
    strings := [(1, (fixedBytes 6 0x2E63746F7200)),
      (2, (fixedBytes 10 0x457863657074696F6E00)),
      (3, (fixedBytes 7 0x4F626A65637400)),
      (4, (fixedBytes 7 0x53797374656D00)),
      (8, (fixedBytes 18 0x417267756D656E74457863657074696F6E00)),
      (9, (fixedBytes 22 0x417267756D656E744E756C6C457863657074696F6E00)),
      (14, (fixedBytes 16 0x53797374656D457863657074696F6E00))],
    blobs := [(11, (fixedBytes 9 0x082003010E0E128240))],
    userStrings := [],
    corlib := 0,
    links := [⟨1, 100666595, 2, 33554673⟩] }]

/-- Forwarders and MethodDef for the InvalidOperationException constructor with an inner
exception. -/
private def invalidOperationInnerDependencies : List MetadataSlice := [{
    assembly := facadeAssembly,
    rows := [(587202561, (fixedBytes 20 0x0B00000000000000000000000100090000000000)),
      (654311620, (fixedBytes 14 0x0000200000000000050008000500)),
      (654311720, (fixedBytes 14 0x0000200000000000060008000500)),
      (654311851, (fixedBytes 14 0x0000200000000000070008000500))],
    strings := [(0, (fixedBytes 1 0x00)),
      (5, (fixedBytes 10 0x457863657074696F6E00)),
      (6, (fixedBytes 26 0x496E76616C69644F7065726174696F6E457863657074696F6E00)),
      (7, (fixedBytes 7 0x4F626A65637400)),
      (8, (fixedBytes 7 0x53797374656D00)),
      (9, (fixedBytes 23 0x53797374656D2E507269766174652E436F72654C696200))],
    blobs := [(1, (fixedBytes 9 0x087CEC85D7BEA7798E))],
    userStrings := [],
    corlib := 1,
    links := [] }, {
    assembly := CoreLib.assembly,
    rows := [(33554576, (fixedBytes 18 0x0120100002000000040000008802A802E505)),
      (33554577, (fixedBytes 18 0x05010000FFFFFFFF000000002402B8021A06)),
      (33554594, (fixedBytes 18 0x0120100003000000040000000000FE021C07)),
      (33554595, (fixedBytes 18 0x09011000FFFFFFFF040000003003FE022507)),
      (33554816, (fixedBytes 18 0x012010000C00000004000000A4078205631B)),
      (33554817, (fixedBytes 18 0x01211000FFFFFFFF04000000A4078205671B)),
      (33554921, (fixedBytes 18 0x012010000E0000000400000040022F067826)),
      (100670309, (fixedBytes 20 0x0000000000008618010000000A000000DF310000)),
      (704643081, (fixedBytes 12 0x0000180016010000FFFFFFFF)),
      (704643082, (fixedBytes 12 0x000004006A010000FFFFFFFF)),
      (704643390, (fixedBytes 12 0x00001800E6020000FFFFFFFF)),
      (704643391, (fixedBytes 12 0x0000010006030000FFFFFFFF))],
    strings := [(1, (fixedBytes 6 0x2E63746F7200)),
      (2, (fixedBytes 10 0x457863657074696F6E00)),
      (3, (fixedBytes 7 0x4F626A65637400)),
      (4, (fixedBytes 7 0x53797374656D00)),
      (12, (fixedBytes 26 0x496E76616C69644F7065726174696F6E457863657074696F6E00)),
      (14, (fixedBytes 16 0x53797374656D457863657074696F6E00))],
    blobs := [(10, (fixedBytes 8 0x072002010E128240))],
    userStrings := [],
    corlib := 0,
    links := [⟨1, 100670309, 2, 33554816⟩] }]

/-- Forwarders and MethodDef for the InvalidOperationException constructor with only a
message. -/
private def invalidOperationMessageDependencies : List MetadataSlice := [{
    assembly := facadeAssembly,
    rows := [(587202561, (fixedBytes 20 0x0B00000000000000000000000100090000000000)),
      (654311720, (fixedBytes 14 0x0000200000000000060008000500)),
      (654311851, (fixedBytes 14 0x0000200000000000070008000500))],
    strings := [(0, (fixedBytes 1 0x00)),
      (6, (fixedBytes 26 0x496E76616C69644F7065726174696F6E457863657074696F6E00)),
      (7, (fixedBytes 7 0x4F626A65637400)),
      (8, (fixedBytes 7 0x53797374656D00)),
      (9, (fixedBytes 23 0x53797374656D2E507269766174652E436F72654C696200))],
    blobs := [(1, (fixedBytes 9 0x087CEC85D7BEA7798E))],
    userStrings := [],
    corlib := 1,
    links := [] }, {
    assembly := CoreLib.assembly,
    rows := [(33554594, (fixedBytes 18 0x0120100003000000040000000000FE021C07)),
      (33554595, (fixedBytes 18 0x09011000FFFFFFFF040000003003FE022507)),
      (33554816, (fixedBytes 18 0x012010000C00000004000000A4078205631B)),
      (33554817, (fixedBytes 18 0x01211000FFFFFFFF04000000A4078205671B)),
      (33554921, (fixedBytes 18 0x012010000E0000000400000040022F067826)),
      (100670308, (fixedBytes 20 0x00000000000086180100000003000000DE310000)),
      (704643081, (fixedBytes 12 0x0000180016010000FFFFFFFF)),
      (704643082, (fixedBytes 12 0x000004006A010000FFFFFFFF)),
      (704643390, (fixedBytes 12 0x00001800E6020000FFFFFFFF)),
      (704643391, (fixedBytes 12 0x0000010006030000FFFFFFFF))],
    strings := [(1, (fixedBytes 6 0x2E63746F7200)),
      (3, (fixedBytes 7 0x4F626A65637400)),
      (4, (fixedBytes 7 0x53797374656D00)),
      (12, (fixedBytes 26 0x496E76616C69644F7065726174696F6E457863657074696F6E00)),
      (14, (fixedBytes 16 0x53797374656D457863657074696F6E00))],
    blobs := [(3, (fixedBytes 5 0x042001010E))],
    userStrings := [],
    corlib := 0,
    links := [⟨1, 100670308, 2, 33554816⟩] }]

/-- Forwarders and MethodDef for the ArgumentException constructor with a message and a
parameter name. -/
private def argumentNameDependencies : List MetadataSlice := [{
    assembly := facadeAssembly,
    rows := [(587202561, (fixedBytes 20 0x0B00000000000000000000000100090000000000)),
      (654311460, (fixedBytes 14 0x0000200000000000010008000500)),
      (654311851, (fixedBytes 14 0x0000200000000000070008000500))],
    strings := [(0, (fixedBytes 1 0x00)),
      (1, (fixedBytes 18 0x417267756D656E74457863657074696F6E00)),
      (7, (fixedBytes 7 0x4F626A65637400)),
      (8, (fixedBytes 7 0x53797374656D00)),
      (9, (fixedBytes 23 0x53797374656D2E507269766174652E436F72654C696200))],
    blobs := [(1, (fixedBytes 9 0x087CEC85D7BEA7798E))],
    userStrings := [],
    corlib := 1,
    links := [] }, {
    assembly := CoreLib.assembly,
    rows := [(33554594, (fixedBytes 18 0x0120100003000000040000000000FE021C07)),
      (33554595, (fixedBytes 18 0x09011000FFFFFFFF040000003003FE022507)),
      (33554673, (fixedBytes 18 0x012010000800000004000000A407B603E00C)),
      (33554674, (fixedBytes 18 0x012010000900000004000000C403B703EE0C)),
      (33554921, (fixedBytes 18 0x012010000E0000000400000040022F067826)),
      (100666596, (fixedBytes 20 0x0000000000008618010000000700000010190000)),
      (704643081, (fixedBytes 12 0x0000180016010000FFFFFFFF)),
      (704643082, (fixedBytes 12 0x000004006A010000FFFFFFFF)),
      (704643224, (fixedBytes 12 0x00002200D0010000FFFFFFFF)),
      (704643225, (fixedBytes 12 0x00000000EE010000FFFFFFFF))],
    strings := [(1, (fixedBytes 6 0x2E63746F7200)),
      (3, (fixedBytes 7 0x4F626A65637400)),
      (4, (fixedBytes 7 0x53797374656D00)),
      (8, (fixedBytes 18 0x417267756D656E74457863657074696F6E00)),
      (9, (fixedBytes 22 0x417267756D656E744E756C6C457863657074696F6E00)),
      (14, (fixedBytes 16 0x53797374656D457863657074696F6E00))],
    blobs := [(7, (fixedBytes 6 0x052002010E0E))],
    userStrings := [],
    corlib := 0,
    links := [⟨1, 100666596, 2, 33554673⟩] }]

/-- Forwarders, MethodDef and interpolated string handler rows for the ArgumentException constructor
with only a message. The handler rows cover a caller that interpolates that message. -/
private def argumentMessageDependencies : List MetadataSlice := [{
    assembly := facadeAssembly,
    rows := [(587202561, (fixedBytes 20 0x0B00000000000000000000000100090000000000)),
      (654311460, (fixedBytes 14 0x0000200000000000010008000500)),
      (654311851, (fixedBytes 14 0x0000200000000000070008000500)),
      (654312018, (fixedBytes 14 0x000020000000000004000A000500))],
    strings := [(0, (fixedBytes 1 0x00)),
      (1, (fixedBytes 18 0x417267756D656E74457863657074696F6E00)),
      (4, (fixedBytes 33 0x44656661756C74496E746572706F6C61746564537472696E6748616E646C657200)),
      (7, (fixedBytes 7 0x4F626A65637400)),
      (8, (fixedBytes 7 0x53797374656D00)),
      (9, (fixedBytes 23 0x53797374656D2E507269766174652E436F72654C696200)),
      (10, (fixedBytes 32 0x53797374656D2E52756E74696D652E436F6D70696C6572536572766963657300))],
    blobs := [(1, (fixedBytes 9 0x087CEC85D7BEA7798E))],
    userStrings := [],
    corlib := 1,
    links := [] }, {
    assembly := CoreLib.assembly,
    rows := [(33554594, (fixedBytes 18 0x0120100003000000040000000000FE021C07)),
      (33554595, (fixedBytes 18 0x09011000FFFFFFFF040000003003FE022507)),
      (33554636, (fixedBytes 18 0x81201000110000000400000088029E03CC0B)),
      (33554673, (fixedBytes 18 0x012010000800000004000000A407B603E00C)),
      (33554674, (fixedBytes 18 0x012010000900000004000000C403B703EE0C)),
      (33554921, (fixedBytes 18 0x012010000E0000000400000040022F067826)),
      (33556422, (fixedBytes 18 0x090110000B0000000D0000003003DC160984)),
      (33556423, (fixedBytes 18 0x01011000FFFFFFFF0D000000DC01E1162584)),
      (100666593, (fixedBytes 20 0x000000000000861801000000030000000A190000)),
      (100697097, (fixedBytes 20 0x00000000000086180100000006000000C2E20000)),
      (100697102, (fixedBytes 20 0x00000000000086001000000004000000CDE20000)),
      (100697105, (fixedBytes 20 0x00000000000186000700000003000000CDE20000)),
      (100697106, (fixedBytes 20 0x00000000000086000600000008000000CEE20000)),
      (704643081, (fixedBytes 12 0x0000180016010000FFFFFFFF)),
      (704643082, (fixedBytes 12 0x000004006A010000FFFFFFFF)),
      (704643224, (fixedBytes 12 0x00002200D0010000FFFFFFFF)),
      (704643225, (fixedBytes 12 0x00000000EE010000FFFFFFFF)),
      (704643904, (fixedBytes 12 0x000000007C0F0000FFFFFFFF)),
      (704643905, (fixedBytes 12 0x00000000B40F0000FFFFFFFF))],
    strings := [(1, (fixedBytes 6 0x2E63746F7200)),
      (3, (fixedBytes 7 0x4F626A65637400)),
      (4, (fixedBytes 7 0x53797374656D00)),
      (6, (fixedBytes 16 0x417070656E64466F726D617474656400)),
      (7, (fixedBytes 14 0x417070656E644C69746572616C00)),
      (8, (fixedBytes 18 0x417267756D656E74457863657074696F6E00)),
      (9, (fixedBytes 22 0x417267756D656E744E756C6C457863657074696F6E00)),
      (11, (fixedBytes 33 0x44656661756C74496E746572706F6C61746564537472696E6748616E646C657200)),
      (13, (fixedBytes 32 0x53797374656D2E52756E74696D652E436F6D70696C6572536572766963657300)),
      (14, (fixedBytes 16 0x53797374656D457863657074696F6E00)),
      (16, (fixedBytes 17 0x546F537472696E67416E64436C65617200)),
      (17, (fixedBytes 10 0x56616C75655479706500))],
    blobs := [(3, (fixedBytes 5 0x042001010E)),
      (4, (fixedBytes 4 0x0320000E)),
      (6, (fixedBytes 6 0x052002010808)),
      (8, (fixedBytes 7 0x06300101011E00))],
    userStrings := [],
    corlib := 0,
    links := [⟨1, 100666593, 2, 33554673⟩, ⟨1, 100697097, 2, 33556422⟩,
      ⟨1, 100697102, 2, 33556422⟩, ⟨1, 100697105, 2, 33556422⟩, ⟨1, 100697106, 2, 33556422⟩] }]

/-- The CoreLib MethodDef of `ArgumentNullException.ThrowIfNull(object, string)`. -/
private def throwIfNullDefinition := 100666611

/-- Forwarder and CoreLib rows for `ArgumentNullException.ThrowIfNull(object, string)`, which a
bound caller may also call. The runtime model of the guard stands for its body. -/
def nullGuardDependencies : List MetadataSlice := [{
    assembly := facadeAssembly,
    rows := [(587202561, (fixedBytes 20 0x0B00000000000000000000000100090000000000)),
      (654311461, (fixedBytes 14 0x0000200000000000020008000500))],
    strings := [(0, (fixedBytes 1 0x00)),
      (2, (fixedBytes 22 0x417267756D656E744E756C6C457863657074696F6E00)),
      (8, (fixedBytes 7 0x53797374656D00)),
      (9, (fixedBytes 23 0x53797374656D2E507269766174652E436F72654C696200))],
    blobs := [(1, (fixedBytes 9 0x087CEC85D7BEA7798E))],
    userStrings := [],
    corlib := 1,
    links := [] }, {
    assembly := CoreLib.assembly,
    rows := [(33554673, (fixedBytes 18 0x012010000800000004000000A407B603E00C)),
      (33554674, (fixedBytes 18 0x012010000900000004000000C403B703EE0C)),
      (33554675, (fixedBytes 18 0x012010000A00000004000000C403B703F80C)),
      (throwIfNullDefinition, (fixedBytes 20 0x00000000000096000F0000000500000025190000)),
      (704643224, (fixedBytes 12 0x00002200D0010000FFFFFFFF)),
      (704643225, (fixedBytes 12 0x00000000EE010000FFFFFFFF))],
    strings := [(4, (fixedBytes 7 0x53797374656D00)),
      (8, (fixedBytes 18 0x417267756D656E74457863657074696F6E00)),
      (9, (fixedBytes 22 0x417267756D656E744E756C6C457863657074696F6E00)),
      (10, (fixedBytes 28 0x417267756D656E744F75744F6652616E6765457863657074696F6E00)),
      (15, (fixedBytes 12 0x5468726F7749664E756C6C00))],
    blobs := [(5, (fixedBytes 6 0x050002011C0E))],
    userStrings := [],
    corlib := 0,
    links := [⟨1, throwIfNullDefinition, 2, 33554674⟩] }]

/-- The CoreLib MethodDefs of the interpolated string handler methods a fold admits. -/
private def interpolationMembers : List (MetadataName × Nat) :=
  [(name!".ctor", 100697097), (name!"AppendLiteral", 100697105),
    (name!"AppendFormatted", 100697106), (name!"ToStringAndClear", 100697102)]

/-- Forwarder and CoreLib rows for the System.Exception constructor with a message, called as
the base constructor of a pinned class. The CoreLib rows carry System.Exception with all of its
fields and System.Object, so the derived class's lineage and instance field count resolve. Their
declaring-type links name the slot the CoreLib slice takes after the caller's own slice and the
facade. -/
private def exceptionMessageDependencies : List MetadataSlice :=
  let core := ExceptionMessageCtor.rows.own
  argumentInnerDependencies.take 1 ++
    [{ core with links := core.links.map fun link => { link with slice := 2 } }]

/-- Physical bodies reached by the constructor with a non-null message argument. -/
def coreBytes : List (BodyEvidence × RawMethod) := [
    ({ RangeCtor.body with names := RangeCtor.names }, RangeCtor.definition),
    ({ ArgumentCtor.body with names := ArgumentCtor.names }, ArgumentCtor.definition),
    ({ SystemExceptionCtor.body with names := SystemExceptionCtor.names }, SystemExceptionCtor.definition),
    ({ ExceptionMessageCtor.body with names := ExceptionMessageCtor.names }, ExceptionMessageCtor.definition),
    ({ ExceptionCtor.body with names := ExceptionCtor.names }, ExceptionCtor.definition),
    ({ ObjectCtor.body with names := ObjectCtor.names }, ObjectCtor.definition),
    ({ SetHResult.body with names := SetHResult.names }, SetHResult.definition)]

/-- Executable definitions in the closed three-argument ArgumentException call graph. -/
private def argumentInnerMethods : List (BodyEvidence × RawMethod) := [
    ({ ArgumentInnerCtor.body with names := ArgumentInnerCtor.names }, ArgumentInnerCtor.definition),
    ({ SystemInnerCtor.body with names := SystemInnerCtor.names }, SystemInnerCtor.definition),
    ({ ExceptionInnerCtor.body with names := ExceptionInnerCtor.names }, ExceptionInnerCtor.definition),
    ({ ExceptionCtor.body with names := ExceptionCtor.names }, ExceptionCtor.definition),
    ({ ObjectCtor.body with names := ObjectCtor.names }, ObjectCtor.definition),
    ({ SetHResult.body with names := SetHResult.names }, SetHResult.definition)]

/-- Executable definitions reached by the InvalidOperationException overload with a message. -/
private def invalidOperationInnerMethods : List (BodyEvidence × RawMethod) :=
  ({ InvalidOperationInnerCtor.body with names := InvalidOperationInnerCtor.names },
    InvalidOperationInnerCtor.definition) :: argumentInnerMethods.tail

/-- Executable definitions reached by the InvalidOperationException overload with only a non-null
message. -/
private def invalidOperationMessageMethods : List (BodyEvidence × RawMethod) :=
  ({ InvalidOperationMessageCtor.body with names := InvalidOperationMessageCtor.names },
    InvalidOperationMessageCtor.definition) :: coreBytes.drop 2

/-- Executable definitions reached by the ArgumentException overload with only a message. -/
private def argumentMessageMethods : List (BodyEvidence × RawMethod) :=
  ({ ArgumentMessageCtor.body with names := ArgumentMessageCtor.names },
    ArgumentMessageCtor.definition) :: coreBytes.drop 2

/-- Admit a managed call or allocation only if the raw site selects its unique physical target. -/
def linked (table : List SpecializedMethod) (raw : RawInstruction) : Option Link := do
  let .call site := raw.operand | none
  let .managed token := site.target | none
  let [(callee,ordinal)] := table.zipIdx.filter (fun item => calleeMatchesSite site token item.1) | none
  if raw.opcode == 0x73 then
    let link := Link.object ordinal callee.closed.objectBases
      (objectFieldOffset callee.closed.objectFieldCount) []
    guard (validateConstructionWith (fun i => table[i]?) raw true (some link) site.method)
    return link
  guard (raw.opcode == 0x28)
  let link := Link.direct ordinal
  guard (validateManagedCallWith table.length (fun i => table[i]?) (fun _ => none)
    raw true (some link) (.call site.method {}))
  return link
/-- Checked links indexed by the original instruction positions. -/
def links (table : List SpecializedMethod) (raw : RawMethod) :=
  raw.code.zipIdx.filterMap fun (op,pc) => (linked table op).map (pc,·)

/-- The scalar and x64 execution profiles with the runtime image's pointer width and byte order. -/
def supportsProfile (profile : FeatureProfile) : Bool :=
  profile.nativeWidth == 64 && profile.littleEndian && profile.architecture != .arm64

/-- Infer scalar stacks along reachable paths from the entry and from every handler start. With no
caller-supplied feature facts, both successors of a conditional are considered and every stack
value has unknown feature bits. -/
private def inferFlow? (raw : RawMethod) (method : Method) (reachable : List Bool)
    (supplied : Option FeatureCertificate) : Option (FeatureCertificate × ScalarCertificate) := do
  let sites := (raw.code.zip (foldRoles raw.code)).toArray
  let facts := supplied.map List.toArray
  let code := method.code.toArray
  guard (sites.size > 0 && facts.all (·.size == sites.size) && code.size == sites.size)
  let context := nativeDispatchContext raw reachable
  let locals := ScalarLocals.indexed raw context
  -- A tree shares unchanged subtrees across updates during kernel reduction.
  let rec visit : Nat → List Nat → Std.TreeMap Nat (List ScalarKind) → Option ScalarCertificate
    | _, [], states => some ((List.range sites.size).map states.get?)
    | 0, _ :: _, _ => none
    | fuel + 1, pc :: pending, states => do
      let (op, role) ← indexedRead? sites pc
      let stack ← states.get? pc
      let emitted ← indexedRead? code pc
      if scalarStoreFault raw op stack emitted locals then return ← visit fuel pending states
      let features ← match facts with
        | none => some (List.replicate stack.length none)
        | some known => (indexedRead? known pc).join.map FeatureFacts.stack
      let after ← scalarTransfer raw op stack role context locals
        (rawBefore (fun index => (indexedRead? sites index).map Prod.fst) pc)
      let next ← featureSuccessors role pc op features
      let mut todo := pending
      let mut incoming := states
      for target in next do
        guard (target < sites.size)
        match incoming.get? target with
        | some known => guard (known == after)
        | none =>
          incoming := incoming.insert target after
          todo := target :: todo
      visit fuel todo incoming
  let roots := (0, []) :: raw.handlers.map fun clause => (clause.handlerStart, clause.entryKinds)
  guard (roots.all fun (pc, _) => pc < sites.size)
  let seeded : Std.TreeMap Nat (List ScalarKind) :=
    roots.foldl (fun states (pc, stack) => states.insert pc stack) ∅
  let states ← visit (sites.size + roots.length) (roots.map Prod.fst) seeded
  let features := supplied.getD (states.map (·.map fun stack =>
    { stack := List.replicate stack.length none, locals := [] }))
  return (features, states)

/-- Physical runtime definitions use the caller's complete pin index, platform and layouts. -/
private def runtimeRow? (table : List SpecializedMethod) (caller : BodyEvidence)
    (profile : FeatureProfile) (environment : LayoutEnvironment)
    (source : BodyEvidence × RawMethod) : Option (MethodEvidence × Method) := do
  let original := source.2
  let body := { source.1 with
    pinned := caller.pinned, platform := caller.platform,
    layoutDeclarations := caller.layoutDeclarations }
  let closed ← instantiateMethod environment.rawLayouts original []
  let live := List.replicate original.code.length true
  let storage ← closedArguments environment.rawLayouts closed live
  let bound := links table closed
  let method ← Method.ofBody? profile environment bound live body original []
  let (features, scalars) ← inferFlow? closed method live none
  let signature ← spelled? body.names.signature
  let item : MethodEvidence := {
    original, body, arguments := [], closed, parameterInput := storage,
    reachable := live, featureStates := features, scalarStates := scalars, layoutUses := [],
    assembly := ⟨coreLibraryAssembly⟩, signature, links := bound }
  return (item, method)

/-- The resource slot exposes the physical getter's metadata, with no executable feature facts. -/
private def resourceDeclaration? (caller : BodyEvidence) (environment : LayoutEnvironment)
    (getter : ResourceGetter) : Option MethodEvidence := do
  let original := getter.raw
  let body := { getter.body with
    names := getter.names, pinned := caller.pinned,
    platform := caller.platform, layoutDeclarations := caller.layoutDeclarations }
  let closed ← instantiateMethod environment.rawLayouts original []
  let storage ← closedArguments environment.rawLayouts closed []
  let signature ← spelled? body.names.signature
  return {
    original, body, arguments := [], closed, parameterInput := storage, reachable := [],
    featureStates := [], scalarStates := [], layoutUses := [], assembly := ⟨coreLibraryAssembly⟩,
    signature }

/-- Physical inputs needed to bind a caller. The executable, closed method, construction
links and scalar certificate are derived after resolving the managed constructor. -/
structure ConstructorSource where
  original : RawMethod
  body : BodyEvidence
  arguments : List TypeExpr
  reachable : List Bool
  featureStates : FeatureCertificate
  layoutUses : List LayoutUse
  dispatchTypes : List DispatchType
  assembly : AssemblyPin
  signature : String

/-- The raw source fields shared with an ordinary extraction. -/
def ConstructorSource.ofEvidence (item : MethodEvidence) : ConstructorSource :=
  ⟨item.original, item.body, item.arguments, item.reachable, item.featureStates,
    item.layoutUses, item.dispatchTypes, item.assembly, item.signature⟩

/-- Live external exception constructions in source instruction order. -/
def ConstructorSource.sites (source : ConstructorSource) : List Nat :=
  (source.original.code.zip source.reachable).zipIdx.filterMap fun ((op, live), pc) => do
    guard (live && op.opcode == 0x73)
    let .call site := op.operand | none
    let _ ← exceptionConstructor? site
    return pc

/-- The physical call graph bound for one constructor overload. `loads` lists the opcodes that
must load the trailing arguments directly before `newobj`, so a declared getter is never
reached. -/
private structure BoundOverload where
  dependencies : List MetadataSlice
  methods : List (BodyEvidence × RawMethod)
  getter : Option ResourceGetter
  loads : List Nat

/-- `ldstr`, which loads a non-null string. -/
private def loadString := 0x72

/-- `ldnull`. -/
private def loadNull := 0x14

/-- The bound overloads by exception owner and declared parameter types. -/
private def boundOverloads : List (ExceptionType × List TypeExpr × BoundOverload) :=
  let message := messageParameter
  [(.argumentOutOfRange, [message, message],
      ⟨rangeDependencies, coreBytes, some rangeResource, [loadString]⟩),
    (.argumentOutOfRange, [message, actualParameter, message],
      ⟨actualDependencies, ({ ActualValueCtor.body with names := ActualValueCtor.names },
        ActualValueCtor.definition) :: coreBytes.tail, some rangeResource, [loadString]⟩),
    (.argument, [message], ⟨argumentMessageDependencies, argumentMessageMethods, none, []⟩),
    (.argument, [message, message], ⟨argumentNameDependencies, coreBytes.tail, none, []⟩),
    (.argument, [message, message, innerParameter],
      ⟨argumentInnerDependencies, argumentInnerMethods, none, []⟩),
    (.invalidOperation, [message],
      ⟨invalidOperationMessageDependencies, invalidOperationMessageMethods,
        some invalidOperationResource, [loadString]⟩),
    (.invalidOperation, [message, innerParameter],
      ⟨invalidOperationInnerDependencies, invalidOperationInnerMethods,
        some invalidOperationResource, [loadString, loadNull]⟩),
    (.baseException, [message], ⟨exceptionMessageDependencies, coreBytes.drop 3, none, []⟩)]

/-- Each token, heap key and link source of a carried slice names one item, and the slices of every
bound overload merge with each other and with those of the `ThrowIfNull` guard. -/
private theorem overload_slices_merge :
    (nullGuardDependencies ++ boundOverloads.flatMap (·.2.2.dependencies)).all (decide ·.Keyed) ∧
      ((boundOverloads.map (·.2.2.dependencies)).foldlM mergeSlices?
        nullGuardDependencies).isSome := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms overload_slices_merge

/-- Select the bound overload from the exception owner and its exact parameter types, as the
extractor's selector does. Binding then checks that the MemberRef resolves to the head method's
MethodDef. -/
private def selectOverload? (raised : ExceptionType) (parameters : List TypeExpr) :
    Option BoundOverload := do
  let (_, _, image) ← boundOverloads.find? fun (owner, declared, _) =>
    owner == raised && declared == parameters
  return image

/-- The bound overload a live external exception constructor selects. -/
private def boundOverload? (opcode : Nat) (constructor : CallSite) : Option BoundOverload := do
  let owner ← exceptionConstructor? constructor
  guard (if owner == .baseException then opcode == 0x28 else opcode == 0x73)
  selectOverload? owner constructor.parameterTypes

/-- The items of `items` with a distinct `key`, each first occurrence in order. -/
private def firstByKey (key : α → Nat) (items : List α) : List α :=
  items.foldl (fun kept item => if kept.any (key · == key item) then kept else kept ++ [item]) []

/-- The runtime definitions and declared getters bound for a set of constructor overloads. A
definition or getter shared between overloads appears once, at its first use, so each call in the
image selects a unique slot. -/
structure ConstructorImage where
  methods : List (BodyEvidence × RawMethod)
  getters : List ResourceGetter

/-- The image of the overloads named by exception owner and exact parameter types. The overloads may
have different dependency slices: each bound caller carries those of the overloads it constructs,
merged into one set. -/
def ConstructorImage.of? (overloads : List (ExceptionType × List TypeExpr)) :
    Option ConstructorImage := do
  let selected ← overloads.mapM fun (raised, parameters) => selectOverload? raised parameters
  guard (!selected.isEmpty)
  return {
    methods := firstByKey (·.2.token) (selected.flatMap (·.methods)),
    getters := firstByKey (·.token) (selected.flatMap (·.getter.toList)) }

/-- The dependency links use positions immediately after the caller's own slice. When the caller
already carries other assemblies, the runtime slices follow them at correspondingly higher
positions. The caller's existing links keep their positions. -/
private def placedAfter (metadata : MethodMetadata) (dependencies : List MetadataSlice) :
    List MetadataSlice :=
  if metadata.others.isEmpty then dependencies else
  dependencies.map fun slice =>
    { slice with links := slice.links.map fun link =>
        { link with slice := metadata.others.length + link.slice } }

/-- The MemberRefs of `ArgumentNullException.ThrowIfNull(object, string)` in an operand table, each
with the CoreLib MethodDef it resolves to. -/
private def nullGuards (operands : List (Nat × RawOperand)) : List (Nat × Nat) :=
  operands.filterMap fun
    | (token, .call site) =>
      if site.method.name == nullGuardEntry.name && site.method.owner == nullGuardEntry.owner &&
          nullGuardEntry.bindsSite site then some (token, throwIfNullDefinition)
      else none
    | _ => none

/-- Bind the live exception constructions at `pcs` in a caller whose program places the image's
methods from slot `base`. Each site selects an overload of the image, and every entry to its
`newobj` runs that overload's literal loads, so a declared getter is never reached. A `call` site
is a base-constructor call, linked directly to the overload's head definition. The caller carries
one slice set merged from the slices of the overloads it constructs. Slices that disagree about a
token, heap entry or link bind nothing. An interpolated string handler local and its calls name the
CoreLib definitions that the facade forwards to. A `ThrowIfNull` call resolves to its CoreLib
definition and keeps its runtime model. -/
def ConstructorImage.bindCaller? (image : ConstructorImage) (base : Nat) (body : BodyEvidence)
    (source : RawMethod) (pcs : List Nat) : Option BoundCaller := do
  let sites ← pcs.mapM fun pc => do
    let site ← source.code[pc]?
    let .call constructor := site.operand | none
    let overload ← boundOverload? site.opcode constructor
    guard (overload.methods.all fun (_, method) =>
      image.methods.any (·.2.token == method.token))
    guard (overload.getter.all fun getter => image.getters.any (·.token == getter.token))
    let (_, callee) ← overload.methods.head?
    let ordinal ← image.methods.findIdx? (·.2.token == callee.token)
    return (pc, site.opcode, overload, callee, base + ordinal)
  let guards := nullGuards body.tokens.operands
  let first :: rest := firstByKey (fun (_, _, _, callee, _) => callee.token) sites | none
  let carried := rest.map (fun (_, _, overload, _) => overload.dependencies) ++
    if guards.isEmpty then [] else [nullGuardDependencies]
  let (_, _, overload, _) := first
  let dependencies ← carried.foldlM mergeSlices? overload.dependencies
  let source := { source with locals := source.locals.map fun type =>
    if type == interpolationHandler then coreInterpolationHandler else type }
  let bound ← body.bindConstructors? source
    (sites.map fun (pc, _, _, callee, _) => (pc, ⟨[], callee, ⟨coreLibraryAssembly⟩⟩))
    (placedAfter body.metadata dependencies) interpolationMembers guards
  let code ← (checkBody bound source []).toOption
  let raw := { source with
    code := code.code, initLocals := code.initLocals, handlers := code.handlers }
  let targets := branchTargets raw.code
  -- Link kind and any required literal loads must agree with the decoded instructions.
  guard (sites.all fun (pc, opcode, overload, _, _) =>
    let loads := overload.loads
    let start := pc - loads.length
    (raw.code[pc]?.map (·.opcode)) == some opcode &&
      pc ≥ loads.length && !targets.contains pc &&
      loads.zipIdx.all fun (opcode, offset) =>
        (raw.code[start + offset]?.map (·.opcode)) == some opcode &&
          !targets.contains (start + offset + 1))
  let links := sites.map fun (pc, opcode, _, callee, ordinal) =>
    (pc, if opcode == 0x28 then Link.direct ordinal
      else Link.object ordinal callee.objectBases (objectFieldOffset callee.objectFieldCount) [])
  return ⟨bound, raw, links⟩

/-- The call table of a program that places `locals` first, then the image's definitions and
its getter declarations. -/
def ConstructorImage.table (image : ConstructorImage) (locals : List SpecializedMethod) :
    List SpecializedMethod :=
  locals ++ (image.methods.map Prod.snd ++ image.getters.map (·.raw)).map
    (⟨[], ·, ⟨coreLibraryAssembly⟩⟩)

/-- The image's executable definitions and getter declarations, in the program that places
`locals` first. Each definition uses the pins, platform and layouts of `caller`. -/
def ConstructorImage.rows? (image : ConstructorImage) (locals : List SpecializedMethod)
    (caller : BodyEvidence) (profile : FeatureProfile) (environment : LayoutEnvironment) :
    Option (List (MethodEvidence × Method) × List MethodEvidence) := do
  let table := image.table locals
  let definitions ← image.methods.mapM (runtimeRow? table caller profile environment)
  let declarations ← image.getters.mapM (resourceDeclaration? caller environment)
  return (definitions, declarations)

/-- The method of the image's definition at `index`, decoded from its closed definition in the
program that places `locals` first. A checked row's body decodes to this method. -/
def ConstructorImage.rowMethod? (image : ConstructorImage) (locals : List SpecializedMethod)
    (profile : FeatureProfile) (environment : LayoutEnvironment) (index : Nat) :
    Option Method := do
  let (_, original) ← image.methods[index]?
  let closed ← instantiateMethod environment.rawLayouts original []
  let live := List.replicate original.code.length true
  let storage ← closedArguments environment.rawLayouts closed live
  (Method.ofClosed? profile environment (links (image.table locals) closed) live closed
    storage).toOption

/-- A successful optional traversal preserves the source and result at each index. -/
private theorem mapM_source {convert : α → Option β} {sources : List α} {results : List β}
    {index : Nat} {result : β} (mapped : sources.mapM convert = some results)
    (selected : results[index]? = some result) :
    ∃ source, sources[index]? = some source ∧ convert source = some result := by
  induction sources generalizing results index with
  | nil =>
    simp at mapped
    subst results
    simp at selected
  | cons first rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at mapped
    obtain ⟨value, firstChecked, tail, restChecked, rfl⟩ := mapped
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
      exact ⟨first, rfl, selected ▸ firstChecked⟩
    | succ index => exact ih restChecked selected
#print axioms mapM_source

/-- The closed decoder selects the same executable method as a physically checked image row. -/
theorem ConstructorImage.rowMethod?_of_validated {image : ConstructorImage}
    {locals : List SpecializedMethod} {caller : BodyEvidence} {profile : FeatureProfile}
    {environment : LayoutEnvironment}
    {package : List (MethodEvidence × Method) × List MethodEvidence}
    {pins platform table} {index : Nat} {method : Method}
    (built : image.rows? locals caller profile environment = some package)
    (validated : package.1.all (ManagedPackage.rowValid environment pins platform table) = true)
    (selected : package.1[index]?.map Prod.snd = some method) :
    image.rowMethod? locals profile environment index = some method := by
  obtain ⟨rows, declarations⟩ := package
  unfold ConstructorImage.rows? at built
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at built
  obtain ⟨written, madeRows, _, _, rfl, rfl⟩ := built
  cases picked : written[index]? with
  | none => simp [picked] at selected
  | some row =>
    obtain ⟨source, atSource, made⟩ := mapM_source madeRows picked
    have valid : MethodEvidenceValid environment.rawLayouts environment.layouts pins platform
        table [] row.1 row.2 :=
      of_decide_eq_true (List.all_eq_true.mp validated row (List.mem_of_getElem? picked))
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, bodyBinds, _⟩ := valid
    unfold runtimeRow? at made
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at made
    obtain ⟨closed, instantiated, storage, stored, executable, decoded, _, _, _, _, same⟩ := made
    subst row
    simp only [picked, Option.map_some, Option.some.injEq] at selected
    subst method
    rw [Method.ofBody?_of_decodes bodyBinds] at decoded
    simpa [ConstructorImage.rowMethod?, atSource, Method.ofRaw?, instantiated, stored, Option.bind]
      using decoded
#print axioms ConstructorImage.rowMethod?_of_validated

/-- Decode a single entry method and the framework methods reached with a non-null message.
The caller must resolve its constructor through the two pinned runtime slices. -/
def constructorImage? (item : ConstructorSource) (pc : Nat)
    (profile : FeatureProfile) (environment : LayoutEnvironment) : Option ManagedPackage := do
  guard (supportsProfile profile && item.arguments.isEmpty)
  let site ← item.original.code[pc]?
  let .call constructor := site.operand | none
  let image ← ConstructorImage.of?
    [(← exceptionConstructor? constructor, constructor.parameterTypes)]
  let bound ← image.bindCaller? 1 item.body item.original [pc]
  let raw := bound.original
  -- This single-entry image supplies only the constructor at the selected call site.
  guard (raw.code.zipIdx.all fun (site, index) =>
    match site.operand with | .call _ => index == pc | _ => true)
  let entry ← Method.ofBody? profile environment bound.links item.reachable bound.body raw []
  let closed ← instantiateMethod environment.rawLayouts raw []
  let storage ← closedArguments environment.rawLayouts closed item.reachable
  let (_, scalars) ← inferFlow? closed entry item.reachable (some item.featureStates)
  let caller : MethodEvidence := {
    original := raw, body := bound.body, closed, parameterInput := storage, links := bound.links,
    scalarStates := scalars, arguments := item.arguments, reachable := item.reachable,
    featureStates := item.featureStates, layoutUses := item.layoutUses,
    dispatchTypes := item.dispatchTypes, assembly := item.assembly, signature := item.signature }
  let own : SpecializedMethod := ⟨[], raw, item.assembly⟩
  let (definitions, declarations) ← image.rows? [own] bound.body profile environment
  return ⟨(caller, entry), definitions, declarations⟩

/-- The pins every package body shares: the source assemblies and CoreLib. The forwarding facade
is carried as a slice of each bound caller and stays unpinned. -/
def packagePins (source : List AssemblyPin) : List AssemblyPin :=
  source ++ [⟨coreLibraryAssembly⟩]

/-- Bind the unique live exception constructor in a closed single-caller extraction. -/
def constructorPackage? (source : ConstructorSource) (imports : List ImportSlot)
    (profile : FeatureProfile) (environment : LayoutEnvironment) : Option ManagedPackage := do
  guard imports.isEmpty
  let [pc] := source.sites | none
  constructorImage? source pc profile environment

/-- Check the executable prefix and its declarations against the extraction's physical inputs. -/
def checkPackage? (package : ManagedPackage) (environment : LayoutEnvironment)
    (pins : List AssemblyPin) (platform : PlatformTable) :
    Option {p : ManagedPackage // p.checked environment (packagePins pins) platform} :=
  if valid : package.checked environment (packagePins pins) platform then some ⟨package, valid⟩
  else none

end CIL.Runtime.Net11WinX64
