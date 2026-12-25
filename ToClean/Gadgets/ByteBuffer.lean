module

public import ToClean.Gadgets.PrefixMask
public import Clean.Gadgets.Bits

/-! # Private bytes at a public capacity

A prefix mask encodes the length and the remaining byte fields are zero. The circuit
accepts exactly the canonical encodings of bounded byte lists. This lets consumers
read the same zero extension as a byte-indexed machine, including beyond the buffer.
-/

@[expose] public section

open Clean

namespace Gadgets.ByteBuffer
open Circuit

/-- Occupancy flags followed by the zero-padded field bytes. -/
abbrev Input (n : Nat) := ProvablePair (fields n) (fields n)

variable {p n : Nat} [Fact p.Prime]

/-- Populate the prefix and all byte fields in a public allocation. -/
def pack (n : Nat) (bytes : List (BitVec 8)) : Input n (F p) :=
  let size := bytes.length
  let data := bytes.toArray
  (Vector.ofFn (fun i => if i.val < size then 1 else 0),
   Vector.ofFn fun i => ((data[i.val]?.getD 0).toNat : F p))

/-- The private byte list represented by this field input. -/
def opened (input : Input n (F p)) : List (BitVec 8) :=
  (input.2.toList.map (fun b => BitVec.ofNat 8 b.val)).take (PrefixMask.length input.1)

theorem opened_pack (hp : 2^8 < p) {bytes : List (BitVec 8)} (room : bytes.length ≤ n) :
    opened (pack (p := p) n bytes) = bytes := by
  have count := PrefixMask.count_eq (pack (p := p) n bytes).1 room (fun i => by simp [pack])
  unfold opened
  rw [count]
  apply List.ext_getElem
  · simp [room]
  · intro i _ hi
    simp only [List.getElem_take, List.getElem_map, Vector.getElem_toList, pack, Vector.getElem_ofFn,
      List.getElem?_toArray, List.getElem?_eq_getElem hi, Option.getD_some, ZMod.val_natCast_of_lt (bytes[i].isLt.trans hp),
      BitVec.ofNat_toNat]
    simp

/-- Read a wire or value with zero extension outside the public allocation. -/
def read {R : Type} [Zero R] (v : Vector R n) (i : Nat) : R := v[i]?.getD 0

theorem read_flag {bytes : List (BitVec 8)} (room : bytes.length ≤ n) (i : Nat) :
    read (pack (p := p) n bytes).1 i = if i < bytes.length then 1 else 0 := by
  by_cases h : i < n
  · simp [read, pack, h]
  · simp [read, pack, h, show ¬i < bytes.length by omega]

theorem read_byte {bytes : List (BitVec 8)} (room : bytes.length ≤ n) (i : Nat) :
    read (pack (p := p) n bytes).2 i = ((bytes[i]?.getD 0).toNat : F p) := by
  by_cases h : i < n
  · simp [read, pack, h]
  · simp [read, pack, h, show ¬i < bytes.length by omega]

theorem eval_read (env : Environment (F p)) (v : Var (fields n) (F p)) (i : Nat) :
    env (read v i) = read (eval env v) i := by
  by_cases h : i < n <;> simp [read, h, circuit_norm, ProvableType.Clean.getElem_eval_fields]

private theorem canonical (input : Input n (F p))
    (mask : (PrefixMask.circuit n).Spec input.1)
    (bounded : ∀ i : Fin n, input.2[i].val < 2^8)
    (zeros : ∀ i : Fin n, (1 - input.1[i]) * input.2[i] = 0) :
    ∃ bytes : List (BitVec 8), bytes.length ≤ n ∧ input = pack n bytes := by
  obtain ⟨k, room, flags⟩ := mask
  let bytes := opened input
  have opening : bytes = (input.2.toList.map fun b => BitVec.ofNat 8 b.val).take k := by
    simp only [bytes, opened, PrefixMask.count_eq _ room flags]
  have length : bytes.length = k := by simp [opening, room]
  refine ⟨bytes, length ▸ room, Prod.ext ?_ ?_⟩
  · ext i hi
    simpa [pack, length] using flags ⟨i,hi⟩
  · ext i hi
    simp only [pack, Vector.getElem_ofFn, List.getElem?_toArray]
    by_cases live : i < bytes.length
    · rw [List.getElem?_eq_getElem live, Option.getD_some]
      have value : bytes[i] = BitVec.ofNat 8 input.2[i].val := by simp [opening]
      have h : input.2[i].val < 2^8 := bounded ⟨i,hi⟩
      rw [value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, ZMod.natCast_zmod_val]
    · have flag := flags ⟨i,hi⟩
      have zero := zeros ⟨i,hi⟩
      simp only [Fin.getElem_fin] at flag zero
      simp only [← length, live, ↓reduceIte] at flag
      simpa [List.getElem?_eq_none (by omega : bytes.length ≤ i), flag] using zero

variable [Fact (p > 2)]

/-- A checked encoding of arbitrary bytes up to the verifier's capacity. -/
def circuit (n : Nat) (hp : 2^8 < p) : FormalAssertion (F p) (Input n) where
  main input := do
    assertion (PrefixMask.circuit n) input.1
    Circuit.forEach input.2 fun b => assertion (ToBits.rangeCheck 8 hp) b
    Circuit.forEach (Vector.ofFn fun i : Fin n => (1 - input.1[i]) * input.2[i]) assertZero
  Spec input := ∃ bytes : List (BitVec 8), bytes.length ≤ n ∧ input = pack n bytes
  soundness := by
    circuit_proof_start [PrefixMask.circuit, ToBits.rangeCheck]
    subst input
    obtain ⟨mask, bounds, zeros⟩ := h_holds
    apply canonical _ mask
    · simpa only [circuit_norm, ProvableType.Clean.getElem_eval_fields] using bounds
    · simpa only [circuit_norm, ProvableType.Clean.getElem_eval_fields] using zeros
  completeness := by
    circuit_proof_start [PrefixMask.circuit, ToBits.rangeCheck]
    obtain ⟨bytes, room, rfl⟩ := h_spec
    have flags (i : Fin n) : (eval env.toEnvironment input_var.1)[i.val] = if i.val < bytes.length then 1 else 0 := by
      simpa only [circuit_norm, pack, Vector.getElem_ofFn] using congrArg (fun x : Input n (F p) => x.1[i]) h_input
    have values (i : Fin n) : (eval env.toEnvironment input_var.2)[i.val] = ((bytes[i.val]?.getD 0).toNat : F p) := by
      simpa only [circuit_norm, pack, Vector.getElem_ofFn, List.getElem?_toArray] using
        congrArg (fun x : Input n (F p) => x.2[i]) h_input
    refine ⟨⟨bytes.length, room, flags⟩, ?_, ?_⟩
    · intro i
      have small := (bytes[i.val]?.getD 0).isLt
      rw [values i, ZMod.val_natCast_of_lt (small.trans hp)]
      exact small
    · intro i
      rw [flags i, values i]
      by_cases live : i.val < bytes.length
      · simp [live]
      · simp [live]

end Gadgets.ByteBuffer
