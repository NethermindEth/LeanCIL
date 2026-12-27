/-!
# CoreCLR string sizes

The decoder and execution model use the same bound on a string's UTF-16 length.
-/

namespace CIL.Safety

/-- CoreCLR's longest string, `CORINFO_String_MaxLength`.
    `AllocateString` throws `OutOfMemoryException` for a longer one. -/
def maxStringLength : Nat := 0x3FFFFFDF

end CIL.Safety
