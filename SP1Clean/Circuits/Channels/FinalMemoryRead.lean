module

public import SP1Clean.Circuits.Channels.FinalMemoryOpening
public import ToClean.Gadgets.AssocRead
public import ToClean.Circuit.AssertionList

/-! # Read a private final-memory opening from physical field cells

A slot carries occupancy, a tagged register or RAM address, and four value limbs.
Fixed nonzero source words follow the private slots. A missing key reads as zero.
The verifier's setup therefore uses only the source snapshot and the slot budget.
-/

@[expose] public section

open Clean

namespace SP1Clean.FinalMemoryChange
open Circuit Semantics

/-- An occupancy flag and a register-or-RAM key. -/
abbrev ReadKey := ProvablePair field Key
/-- A lookup key together with four field limbs for its word. -/
abbrev Entry := ProvablePair ReadKey Word
/-- A public number of private memory slots in first-match order. -/
abbrev Opening (n : Nat) := ProvableVector Entry n

variable {p : Nat} [Fact p.Prime]

/-- Store a native change with its complete key and value in the private opening. -/
def live (e : MemLoc × BitVec 64) : Entry (ZMod p) := ((1,encode e.1),Word.ofBitVec64 e.2)

/-- Encode a native change or an unoccupied slot. -/
def encodeSlot : Option (MemLoc × BitVec 64) → Entry (ZMod p)
  | some e => live e
  | none => ((0,encode (.reg 0)),Word.ofBitVec64 0)

/-- The all-zero fallback for the sparse source ROM. -/
def zeroSnapshot : MemorySnapshot := ⟨Vector.replicate 32 0, ⟨[]⟩⟩

private theorem zero_read (q : MemLoc) : zeroSnapshot.read q = 0 := by
  cases q <;> simp [MemorySnapshot.read, zeroSnapshot, ByteMemory.readWord, ByteMemory.wordBytes,
    Word.bytesValue]

/-- Public source ROM only includes words differing from zero in the native address window. -/
def sourceRows (s : MemorySnapshot) : List (Entry (ZMod p)) := (zeroSnapshot.patch s).map live

/-- A functional read of the private opening over the public source. -/
def read (s : MemorySnapshot) (es : List (Entry (ZMod p))) (key : Key (ZMod p)) : Word (ZMod p) :=
  (((es ++ sourceRows s).lookup (1,key)).getD (Word.ofBitVec64 0))

/-- Private slots, query, expected complete word, and physical activity. -/
abbrev Query (n : Nat) := ProvablePair (Opening n) (ProvablePair Key (ProvablePair Word field))

/-- Append the public source ROM and wire the query with a zero fallback. -/
def args {m n : Nat} {R : Type} [One R] (rom : Vector (Entry R) m) (zero : Word R) (x : Query n R) :
    ProvablePair (Gadgets.AssocRead.Input ReadKey 4 (n+m)) (ProvablePair Word field) R :=
  ((x.1 ++ rom, ((1,x.2.1),zero)), x.2.2)

/-- Check any active physical word against the shared final-memory fields. -/
def readCircuit (s : MemorySnapshot) (n : Nat) : FormalAssertion (ZMod p) (Query n) :=
  let rows := sourceRows (p := p) s
  let rom : Opening rows.length (ZMod p) := ⟨rows.toArray, by simp⟩
  (Gadgets.AssocRead.check ReadKey 4 (n + rows.length)).contramap (J := Query n)
    (args (const (M := Opening rows.length) rom) (const (M := Word) (Word.ofBitVec64 0)))
    (args rom (Word.ofBitVec64 0)) (fun env x => by
      simp [args, circuit_norm])

theorem readCircuit_spec (s : MemorySnapshot) (n : Nat) (x : Query n (ZMod p)) :
    (readCircuit s n).Spec x ↔ (x.2.2.2 ≠ 0 → read s x.1.toList x.2.1 = x.2.2.1) := by
  simp [readCircuit, FormalAssertion.contramap, Gadgets.AssocRead.check, args, read]

variable [Fact (2 ^ 17 < p)]

private theorem lookup_live (s : MemorySnapshot) (es : List (MemLoc × BitVec 64)) (q : MemLoc) :
    (((es.map live).lookup (1,encode (p := p) q)).getD (Word.ofBitVec64 (s.read q))) =
    Word.ofBitVec64 ((s.applyPatch es).read q) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hit : (encode (p := p) q = encode e.1) ↔ q = e.1 := encode_injective.eq_iff
    by_cases same : q = e.1
    · simp [live, same, MemorySnapshot.applyPatch, MemorySnapshot.read_setWord]
    · have ne : ((1,encode (p := p) q) : ReadKey (ZMod p)) ≠ (1,encode e.1) := fun h => same (hit.mp (congrArg Prod.snd h))
      simpa [live, List.lookup_cons, beq_eq_false_iff_ne.mpr ne,
        MemorySnapshot.applyPatch, MemorySnapshot.read_setWord, Ne.symm same] using ih

theorem sourceRows_read (s : MemorySnapshot) (q : MemLoc) (bound : q.busAddress < 2 ^ 48) :
    ((sourceRows s).lookup (1,encode (p := p) q)).getD (Word.ofBitVec64 0) = Word.ofBitVec64 (s.read q) := by
  have h := lookup_live (p := p) zeroSnapshot (zeroSnapshot.patch s) q
  rwa [zero_read, MemorySnapshot.read_applyPatch_of_checkFinal (MemorySnapshot.checkFinal_patch ..) q bound] at h

/-- Decode the field representation without assuming canonical prover inputs. A slot
whose key cannot match any encoded location makes no change to native memory. -/
def decodeSlot (row : Entry (ZMod p)) : Option (MemLoc × BitVec 64) :=
  if row.1.1 = 1 ∧ encode (decode row.1.2) = row.1.2 then
    some (decode row.1.2,Word.toBitVec64 row.2)
  else none

/-- At every native address, any raw opening has one consistent register/RAM
interpretation, including duplicate keys and inactive slots carrying arbitrary values. -/
theorem read_decodes (s : MemorySnapshot) (es : List (Entry (ZMod p))) (q : MemLoc) (bound : q.busAddress < 2 ^ 48) :
    Word.toBitVec64 (read s es (encode q)) = (s.applyPatch (es.filterMap decodeSlot)).read q := by
  induction es with
  | nil =>
    change Word.toBitVec64 (((sourceRows s).lookup (1, encode q)).getD (Word.ofBitVec64 0)) = s.read q
    rw [sourceRows_read (p := p) s q bound, Word.toBitVec64_ofBitVec64]
  | cons e rest ih =>
    obtain ⟨⟨on,k⟩,w⟩ := e
    by_cases hit : (1,encode (p := p) q) = (on,k)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
      simp [read, decodeSlot, decode_encode, MemorySnapshot.applyPatch, MemorySnapshot.read_setWord]
    · by_cases valid : on = 1 ∧ encode (decode k) = k
      · have lost : ((1,encode (p := p) q) : ReadKey (ZMod p)) ≠ (1,k) := valid.1 ▸ hit
        have diff : decode k ≠ q := fun h => hit (Prod.ext valid.1.symm (h ▸ valid.2))
        simpa [read, List.lookup_cons, beq_eq_false_iff_ne.mpr lost, decodeSlot, valid,
          MemorySnapshot.applyPatch, MemorySnapshot.read_setWord, diff] using ih
      · simpa [read, List.lookup_cons, beq_eq_false_iff_ne.mpr hit, decodeSlot, valid] using ih

/-- Canonical slot encodings preserve all four field limbs, even when their
physical order differs from the order chosen by the patch generator. -/
theorem read_slots (s : MemorySnapshot) {n} (slots : Vector (Option (MemLoc × BitVec 64)) n)
    (q : MemLoc) (bound : q.busAddress < 2 ^ 48) :
    read s (slots.map (encodeSlot (p := p))).toList (encode q) =
      Word.ofBitVec64 ((s.applyPatch (slots.toList.filterMap id)).read q) := by
  have skip (xs : List (Option (MemLoc × BitVec 64))) :
      (xs.map (encodeSlot (p := p))).lookup (1,encode q) = ((xs.filterMap id).map live).lookup (1,encode q) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases x with
      | none =>
        have ne : ((1,encode (p := p) q) : ReadKey (ZMod p)) ≠ (0, encode (.reg 0)) :=
          fun eq => one_ne_zero (congrArg Prod.fst eq)
        simp only [List.map_cons, encodeSlot, List.lookup_cons, beq_eq_false_iff_ne.mpr ne,
          List.filterMap_cons_none (show id none = (none : Option (MemLoc × BitVec 64)) by rfl)]
        exact ih
      | some e => simp [encodeSlot, live, List.lookup_cons, ih]
  rw [read, Vector.toList_map, List.lookup_append, Option.getD_or, sourceRows_read s q bound,
    skip, lookup_live]

/-- Every honest bounded opening reads the complete original outgoing word in the arithmetic field. -/
theorem read_encoded (s t : MemorySnapshot) {n} {slots} (opened : s.openPatch? t n = some slots)
    (q : MemLoc) (bound : q.busAddress < 2 ^ 48) :
    read s (slots.map (encodeSlot (p := p))).toList (encode q) = Word.ofBitVec64 (t.read q) := by
  rw [read_slots _ _ _ bound, MemorySnapshot.openPatch?_entries opened,
    MemorySnapshot.read_applyPatch_of_checkFinal (MemorySnapshot.checkFinal_patch s t) q bound]

end SP1Clean.FinalMemoryChange
