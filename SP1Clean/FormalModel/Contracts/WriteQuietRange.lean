module

public import SP1Clean.FormalModel.Contracts.WriteProbe
public import SP1Clean.Semantics.Memory.WordIntervalTable

/-! # Sharing one fixed word across untouched WRITE addresses

A checked interval is clipped to one fixed snapshot row and one gap between consecutive
original Memory ranks. RAM keys are byte addresses. The ordered inventory uses address
plus one so that its initial sentinel can precede the zero register.
-/

public section

open Clean

namespace SP1Clean.WriteProbe.QuietRange

open Semantics

/-- The source word and both ordered ranks are also the physical membership messages. -/
structure Inputs (F : Type) where
  /-- Previous rank of an original ordered Memory edge. -/
  previous : Word F
  /-- Following rank, including the terminal sentinel. -/
  current : Word F
  /-- The preprocessed word interval from the source snapshot. -/
  source : WordIntervalRow F
  /-- Inclusive byte address of the first covered guest word. -/
  firstKey : fields 3 F
  /-- Inclusive byte address of the last covered guest word. -/
  lastKey : fields 3 F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- Every clock cut in the shard uses the same source word on an untouched interval. -/
@[expose] def Inputs.version {F : Type} [Zero F] [OfNat F 65535] (r : Inputs F) : Version F :=
  ⟨r.firstKey, r.lastKey, 0, #v[65535,65535,65535], r.source.value⟩

/-- The inclusive keys name a nonempty guest interval inside the fixed source and the open rank gap. -/
structure Spec {p : ℕ} [NeZero p] (r : Inputs (ZMod p)) : Prop where
  firstBound : Address.Bounded r.firstKey
  lastBound : Address.Bounded r.lastKey
  guest : 2^16 ≤ Address.toNat r.firstKey
  ordered : Address.toNat r.firstKey ≤ Address.toNat r.lastKey
  sourceLower : Word.toNat r.source.lower ≤ Address.toNat r.firstKey
  sourceUpper : Address.toNat r.lastKey < Word.toNat r.source.upper
  gapLower : Word.toNat r.previous ≤ Address.toNat r.firstKey
  gapUpper : Address.toNat r.lastKey + 1 < Word.toNat r.current

/-- A genuine probe of this version reads the fixed source word at its actual aligned key.
The same key lies strictly between the two authenticated original ranks. -/
theorem Spec.read {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] {r : Inputs (ZMod p)} (spec : Spec r)
    (memory : ByteMemory) (name : String) (member : (memory.wordTable (2^45) name).Spec r.source)
    {q : WriteProbe.Inputs (ZMod p)} (probe : WriteProbe.Spec q) (same : q.version = r.version) :
    let key := Address.toNat q.key
    2^16 ≤ key ∧ key % 8 = 0 ∧ Word.toNat r.previous < key + 1 ∧ key + 1 < Word.toNat r.current ∧
      Word.toBitVec64 q.read.value = memory.readWord key := by
  obtain ⟨_,valid,_,_,_,_,_,_,_,_,first,last⟩ := probe
  rw [same] at first last
  change Address.toNat r.firstKey ≤ _ at first
  change _ ≤ Address.toNat r.lastKey at last
  have guest := spec.guest.trans first
  have aligned : Address.toNat q.key % 8 = 0 := by
    rcases valid with reg | ram
    · omega
    · exact ram.2.2
  have fixed := memory.wordTable_read (2^45) name (by decide) r.source member _ aligned
    ⟨spec.sourceLower.trans first,last.trans_lt spec.sourceUpper⟩
  exact ⟨guest, aligned, Nat.lt_succ_of_le (spec.gapLower.trans first),
    (Nat.succ_le_succ last).trans_lt spec.gapUpper, (congrArg (fun v => Word.toBitVec64 v.value) same).trans fixed.2.2⟩

end SP1Clean.WriteProbe.QuietRange
