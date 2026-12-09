module

public import SP1Clean.Semantics.Execution.ProgramImage
public import SP1Clean.Semantics.Memory.MemoryWord
public import Std.Data.TreeSet.Lemmas
public import Std.Data.TreeMap.Lemmas

/-! # Word map supplied to SP1 program setup

Each explicitly loaded byte allocates its aligned eight-byte word, including zero bytes.
The loaded byte image and the decoded instruction ROM are separate program fields.
An index lets setup read the entire image without repeatedly scanning its byte list.
-/

@[expose] public section

namespace SP1Clean.Semantics

namespace ByteMemory

/-- Index first-match sparse memory, preserving shadowing by the most recent entry. -/
def byteIndex (m : ByteMemory) : Std.TreeMap Nat (BitVec 8) :=
  m.entries.foldr (fun e t => t.insert e.1 e.2) ∅

theorem byteIndex_read (m : ByteMemory) (k : Nat) : (m.byteIndex[k]?).getD 0 = m.read k := by
  rcases m with ⟨xs⟩
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨i,v⟩
    unfold byteIndex at *
    simp only [List.foldr_cons,Std.TreeMap.getElem?_insert,ByteMemory.read,List.find?_cons] at *
    by_cases same : i = k
    · simp [same]
    · have different : (i == k) = false := beq_eq_false_iff_ne.mpr same
      simpa [same,different] using ih

/-- Eight little-endian bytes from an already indexed image. -/
def indexedWord (t : Std.TreeMap Nat (BitVec 8)) (k : Nat) : BitVec 64 :=
  Word.bytesValue (Vector.ofFn fun (i : Fin 8) => (t[(k + i.val : Nat)]?).getD 0)

theorem indexedWord_eq (m : ByteMemory) (k : Nat) : indexedWord m.byteIndex k = m.readWord k := by
  unfold indexedWord readWord wordBytes
  congr 1
  apply congrArg Vector.ofFn
  funext i
  exact byteIndex_read m (k + i.val)

end ByteMemory

namespace ProgramImage

/-- Only bytes of the loaded image allocate words. The decoded ROM can exist independently. -/
def loadedWordAddresses (image : ProgramImage) : List Nat :=
  image.image.map fun (addr, _) => addr.toNat / 8 * 8

/-- Rust's initialized memory image, before an instruction-ROM overlay. -/
def loadedBytes (image : ProgramImage) : ByteMemory :=
  ⟨image.image.map fun (address,b) => (address.toNat,b)⟩

/-- Enumerate each occupied word once in address order. -/
def loadedWordMap (image : ProgramImage) : List (Nat × BitVec 64) :=
  let index := image.loadedBytes.byteIndex
  (Std.TreeSet.ofList image.loadedWordAddresses).toList.map fun k => (k, ByteMemory.indexedWord index k)

theorem mem_loadedWordMap (image : ProgramImage) (k : Nat) (w : BitVec 64) :
    (k,w) ∈ image.loadedWordMap ↔ k ∈ image.loadedWordAddresses ∧ image.loadedBytes.readWord k = w := by
  simp [loadedWordMap,ByteMemory.indexedWord_eq]

theorem loadedWordMap_keys_nodup (image : ProgramImage) : (image.loadedWordMap.map Prod.fst).Nodup := by
  let keys := Std.TreeSet.ofList image.loadedWordAddresses
  change ((keys.toList.map _).map Prod.fst).Nodup
  simp only [List.map_map,Function.comp_def,List.map_id']
  exact keys.distinct_toList.imp (fun {i j} h (e : i = j) => h (by simp [e]))

end ProgramImage
end SP1Clean.Semantics
