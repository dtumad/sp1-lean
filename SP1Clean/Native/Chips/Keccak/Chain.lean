module

public import SP1Clean.Native.Chips.Keccak.Balance
public import SP1Clean.Semantics.Host.Keccak

/-! # Constructing all 24 physical Keccak rounds from the initial state -/

@[expose] public section

namespace SP1Clean.Native.Keccak.Permute
open Specs.Keccak256
variable {p : ℕ} [Fact p.Prime] [large : Fact (2 ^ 16 < p)]

/-- The 25 materialized lanes at a round boundary, including the final boundary. -/
def stateAt (initial : Lanes) (n : ℕ) : Lanes :=
  Semantics.Keccak.ofState ((roundConstants.toList.take n).foldl keccakRound initial.toState)

theorem stateAt_zero (initial : Lanes) : stateAt initial 0 = initial := by
  simp [stateAt, Semantics.Keccak.ofState_toState]

private theorem fold_rounds (initial : Lanes) (constants : List UInt64) :
    constants.foldl keccakRound initial.toState = (constants.foldl Lanes.round initial).toState := by
  induction constants generalizing initial with
  | nil => rfl
  | cons c cs ih => simpa only [List.foldl_cons, Lanes.keccakRound_toState] using ih (initial.round c)

theorem stateAt_succ (initial : Lanes) (r : Fin 24) :
    stateAt initial (r.val + 1) = (stateAt initial r.val).round roundConstants[r] := by
  simp only [stateAt, fold_rounds, Semantics.Keccak.ofState_toState,
    List.take_succ_eq_append_getElem (l := roundConstants.toList) (i := r.val) (by simp),
    List.foldl_append, List.foldl_cons, List.foldl_nil, Vector.getElem_toList, Lanes.keccakRound_toState, Fin.getElem_fin]

theorem stateAt_last (initial : Lanes) : stateAt initial 24 = Semantics.Keccak.permute initial := by
  simp [stateAt, Semantics.Keccak.permute, keccakPermutation, ← Vector.foldl_toList, List.take_of_length_le]

omit [Fact p.Prime] in
theorem decode_limbs (state : Lanes) : decodeState (limbColumns (p := p) state) = state := by
  funext x y
  change laneOf (Vector.ofFn fun l => (limbColumns (p := p) state)[limbIndex y x l]) = _
  have eq : (Vector.ofFn fun l => (limbColumns (p := p) state)[limbIndex y x l]) = limbsOfLane (state x y) := by
    ext l hl
    simp only [Vector.getElem_ofFn]
    exact limbColumns_get state y x ⟨l, hl⟩
  rw [eq, laneOf_limbsOfLane large.out]

private theorem unpack_columns {cells : Vector (F p) 100}
    (bounded : ∀ y x l, cells[limbIndex y x l].val < 2 ^ 16) :
    limbColumns (decodeState cells) = cells := by
  ext i hi
  let idx : Fin 100 := ⟨i, hi⟩
  let x : Fin 5 := ⟨i / 4 % 5, by omega⟩
  let y : Fin 5 := ⟨i / 20, by omega⟩
  let l : Fin 4 := ⟨i % 4, by omega⟩
  have index : idx = limbIndex y x l := by apply Fin.ext; dsimp [limbIndex, y, x, l, idx]; omega
  apply (congrArg (fun j : Fin 100 => (limbColumns (decodeState cells))[j] = cells[j]) index).mpr
  rw [limbColumns_get]
  have eq := limbsOfLane_laneOf large.out (limbs := Vector.ofFn fun j => cells[limbIndex y x j])
    (fun j => by simpa only [Fin.getElem_fin, Vector.getElem_ofFn] using bounded y x j)
  exact (congrArg (fun w : Vector (F p) 4 => w[l.val]) eq).trans (by simp)

theorem row_output (preimage state : Lanes) (r : Fin 24) (hi lo : F p) (addr : Vector (F p) 3) :
    (outgoing (row preimage state r hi lo addr true)).state = limbColumns (state.round roundConstants[r]) := by
  let v := populate (p := p) preimage state r
  have spec := populate_spec (p := p) large.out preimage state r
  obtain ⟨_, normalized, step⟩ := round_of_specs (row := v) (r := r) large.out rfl spec.2.1 spec.2.2.1 spec.2.2.2
  have decode : decodeState (output v) = state.round roundConstants[r] := by
    rw [decode_output, step]
    exact congrArg (fun s : Lanes => s.round roundConstants[r]) (decode_limbs state)
  change output v = limbColumns _
  rw [← decode, unpack_columns (fun y x l => by rw [output_at]; exact normalized y x l)]

/-- The complete round table for this call, in execution order. -/
def chain (initial : Lanes) (hi lo : F p) (ptr : Vector (F p) 3) (r : Fin 24) : Inputs (F p) :=
  let packed := (roundConstants.toList.take r.val).foldl keccakRound initial.toState
  row initial (Semantics.Keccak.ofState packed) r hi lo ptr true

theorem chain_spec (initial : Lanes) (hi lo : F p) (ptr : Vector (F p) 3) (r : Fin 24) :
    Spec (chain initial hi lo ptr r) := row_spec ..

/-- Message at a cut in the canonical sequence of 24 rounds. -/
def boundary (initial : Lanes) (hi lo : F p) (ptr : Vector (F p) 3) (n : ℕ) : Message (F p) :=
  ⟨hi, lo, ptr, n, limbColumns (stateAt initial n)⟩

omit large in
theorem chain_incoming (initial : Lanes) (hi lo : F p) (ptr : Vector (F p) 3) (r : Fin 24) :
    incoming (chain initial hi lo ptr r) = boundary initial hi lo ptr r.val := rfl

theorem chain_outgoing (initial : Lanes) (hi lo : F p) (ptr : Vector (F p) 3) (r : Fin 24) :
    outgoing (chain initial hi lo ptr r) = boundary initial hi lo ptr (r.val + 1) := by
  have out := row_output initial (stateAt initial r.val) r hi lo ptr
  simp only [outgoing, row, ↓reduceIte] at out
  change outgoing (row initial (stateAt initial r.val) r hi lo ptr true) = _
  simp only [outgoing, row, boundary, ↓reduceIte, Nat.cast_succ, out, stateAt_succ]

/-- A full generated call has one initial send and one final receive. All 24 intermediate
pairs cancel with their actual integer multiplicities. -/
theorem chain_balance (initial : Lanes) (hi lo : F p) (ptr : Vector (F p) 3) :
    let rows : Multiset (Inputs (F p)) := ↑(List.ofFn (chain initial hi lo ptr))
    {boundary initial hi lo ptr 0} + rows.map outgoing =
      {boundary initial hi lo ptr 24} + rows.map incoming := by
  let b := fun n : Fin 25 => boundary initial hi lo ptr n.val
  have left := List.ofFn_succ (f := b)
  have right := List.ofFn_succ_last (f := b)
  have permutation := congrArg (fun xs : List (Message (F p)) => (xs : Multiset (Message (F p)))) (left.symm.trans right)
  change {b 0} + ↑(List.ofFn fun i : Fin 24 => b i.succ) =
    (↑(List.ofFn fun i : Fin 24 => b i.castSucc) : Multiset _) + {b (Fin.last 24)} at permutation
  rw [add_comm _ {b (Fin.last 24)}] at permutation
  simpa only [Multiset.map_coe, List.map_ofFn, Function.comp_def, chain_incoming, chain_outgoing,
    b, Fin.val_last, Fin.val_succ, Fin.val_castSucc, Fin.val_zero] using permutation

end SP1Clean.Native.Keccak.Permute
