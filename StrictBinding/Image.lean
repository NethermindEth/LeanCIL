import StrictBinding.Error
import CIL.Crypto.Words

/-!
# Image bytes and reads

An `ImageBytes` constant packs up to 64 big-endian 64-byte chunks into each page.
SHA-256 and container reads use the same chunk accessor on the same pages.

`ImageBytes.wellFormed` checks the page widths and the padding after the last file byte.
The balanced tree indexes whole pages so preparing an image never expands all its chunks.
Reads unpack just the chunks they touch and join their values pairwise.
-/

namespace StrictBinding

open CIL.Crypto (joinValues bytesValue littleEndian chunkValues)

/-- The bits in one 64-byte chunk. -/
def chunkBits : Nat := 512

/-- The most chunks a page holds, so literals and nesting stay small. -/
def pageChunks : Nat := 64

/-- A page of `count` chunks packed in big-endian order, including leading zero chunks. -/
structure ImagePage where
  count : Nat
  code : Nat

/-- The chunk at a zero-based index in the page. -/
def ImagePage.at (page : ImagePage) (index : Nat) : Nat :=
  let shift := chunkBits * (page.count - 1 - index)
  Nat.mod (Nat.shiftRight page.code shift) (2 ^ chunkBits)

/-- The page's chunks in file order. -/
def ImagePage.chunks (page : ImagePage) : List Nat :=
  (List.range page.count).map page.at

/-- A page packed from chunks. An oversized input chunk invalidates the page. -/
def ImagePage.ofChunks (chunks : List Nat) : ImagePage :=
  if chunks.all (· < 2 ^ chunkBits) then
    let code := chunks.foldl (fun code chunk => Nat.lor (Nat.shiftLeft code chunkBits) chunk) 0
    ⟨chunks.length, code⟩
  else ⟨0, 0⟩

/-- A file zero-padded to a multiple of 64 bytes, as big-endian chunks in pages. -/
structure ImageBytes where
  /-- The length of the file in bytes, before padding. -/
  length : Nat
  pages : List ImagePage

/-- The chunks of all pages, in file order. -/
def ImageBytes.chunks (image : ImageBytes) : List Nat :=
  image.pages.flatMap ImagePage.chunks

/-- Each page fits its declared width and all pages cover the file with zero padding. -/
def ImageBytes.wellFormed (image : ImageBytes) : Bool :=
  let count := image.pages.foldl (fun total page => total + page.count) 0
  count == (image.length + 63) / 64 &&
    image.pages.all (fun page => 0 < page.count && page.count <= pageChunks &&
      Nat.shiftRight page.code (chunkBits * page.count) == 0) &&
    (image.pages.getLastD ⟨0, 0⟩).code % 2 ^ (8 * (64 * count - image.length)) == 0

/-- The chunks of an image in a balanced tree, each node knowing how many chunks it holds. -/
inductive ChunkTree where
  | leaf (page : ImagePage)
  | node (count : Nat) (left right : ChunkTree)

/-- The number of chunks in a tree. -/
def ChunkTree.count : ChunkTree → Nat
  | .leaf page => page.count
  | .node count _ _ => count

/-- The chunk at an index, found by descending one subtree per level. -/
def ChunkTree.at : ChunkTree → Nat → Nat
  | .leaf page, index => page.at index
  | .node _ left right, index =>
    if index < left.count then left.at index else right.at (index - left.count)

/-- Adjacent trees joined under one node each. -/
def pairTrees : List ChunkTree → List ChunkTree
  | left :: right :: rest => .node (left.count + right.count) left right :: pairTrees rest
  | trees => trees

/-- One tree over all the given trees, built level by level. -/
def buildTree : Nat → List ChunkTree → Option ChunkTree
  | 0, trees => trees.head?
  | fuel + 1, trees =>
    match trees with
    | [] => none
    | [single] => some single
    | _ => buildTree fuel (pairTrees trees)

/-- A checked image, ready to be read. -/
structure ImageView where
  length : Nat
  chunks : Option ChunkTree

/-- The view of a well-formed image. -/
def ImageView.ofImage (image : ImageBytes) : Except AuditError ImageView :=
  if image.wellFormed then
    .ok { length := image.length, chunks := buildTree image.pages.length (image.pages.map .leaf) }
  else .error .malformedImage

/-- Most metadata fields occupy one chunk. Wider ranges concatenate all chunks in order. -/
def ChunkTree.window (tree : ChunkTree) (first last : Nat) : Nat :=
  if first == last then tree.at first
  else
    let held := (List.range (last - first + 1)).map fun index =>
      (tree.at (first + index), chunkBits)
    (joinValues held.length held).1

/-- The big-endian value of the `count` bytes at `offset`. -/
def ImageView.slice (view : ImageView) (offset count : Nat) : Except AuditError Nat :=
  match view.chunks with
  | some tree =>
    if offset + count <= view.length then
      if count == 0 then .ok 0
      else
        let first := offset / 64
        let last := (offset + count - 1) / 64
        let trailing := 8 * (64 * (last + 1) - (offset + count))
        .ok (Nat.mod (Nat.shiftRight (tree.window first last) trailing) (2 ^ (8 * count)))
    else .error (.outsideImage offset count)
  | none =>
    if count == 0 && offset <= view.length then .ok 0 else .error (.outsideImage offset count)

/-- The little-endian unsigned integer of `count` bytes at `offset`, as PE and metadata store
    integers. -/
def ImageView.u (view : ImageView) (offset count : Nat) : Except AuditError Nat :=
  (view.slice offset count).map (littleEndian count)

/-- The bytes at `offset` are exactly `bytes`, each a byte value. -/
def ImageView.hasBytesAt (view : ImageView) (offset : Nat) (bytes : List Nat) :
    Except AuditError Bool := do
  pure (bytes.all (· < 256) && (← view.slice offset bytes.length) == bytesValue bytes)

/-- The `count` bytes at `offset` as a byte list. -/
def ImageView.bytes (view : ImageView) (offset count : Nat) : Except AuditError (List Nat) :=
  (List.range count).mapM fun index => view.slice (offset + index) 1

/-- Splits a list into pages of at most `pageChunks` items. -/
def paginate : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | fuel + 1, chunks =>
    if chunks.isEmpty then [] else chunks.take pageChunks :: paginate fuel (chunks.drop pageChunks)

/-- The image of a file given as bytes, for tests and small inputs. -/
def ImageBytes.ofBytes (bytes : List Nat) : ImageBytes :=
  let pages := paginate bytes.length (chunkValues bytes.length bytes)
  { length := bytes.length, pages := pages.map ImagePage.ofChunks }

/-- An image together with the assembly identity it must spell. -/
structure PinnedImage where
  identity : String
  image : ImageBytes

end StrictBinding
