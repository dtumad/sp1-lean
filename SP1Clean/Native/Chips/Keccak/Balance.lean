module

public import SP1Clean.Native.Chips.Keccak.Permute
public import Mathlib.Data.Multiset.MapFold

/-! # Keccak bus balance across unordered round rows

Completing the remaining rounds gives the same keyed final state on either side of an
active row. Mapping the entire balanced multiset therefore cancels all internal rounds,
including repeated occurrences. The result retains both clock limbs and the state pointer.
-/

@[expose] public section

namespace SP1Clean.Native.Keccak.Permute
open Specs.Keccak256
variable {p : ℕ} [Fact p.Prime]

/-- Reassemble the 25 lanes from a message's 100 little-endian limbs. -/
def decodeState (words : Vector (F p) 100) : Lanes :=
  lanesOf fun y x => Vector.ofFn fun l => words[limbIndex y x l]

omit [Fact p.Prime] in
theorem decode_output (row : Row (F p)) :
    decodeState (output row) = lanesOf row.aPrimePrimePrimeLane := by
  funext x y
  apply congrArg laneOf
  ext l hl
  simp only [Row.aPrimePrimePrimeLane, Vector.getElem_ofFn]
  exact output_at row x y ⟨l, hl⟩

/-- Key and terminal state reached by applying every constant at or beyond the message index. -/
def terminal (msg : Message (F p)) : F p × F p × Vector (F p) 3 × Lanes :=
  (msg.clkHigh, msg.clkLow, msg.stateAddr,
    (roundConstants.toList.drop msg.index.val).foldl Lanes.round (decodeState msg.state))

theorem terminal_zero (hi lo : F p) (ptr : Vector (F p) 3) (cells : Vector (F p) 100) :
    terminal ⟨hi, lo, ptr, 0, cells⟩ = (hi, lo, ptr, (decodeState cells).permutation) := by
  simp [terminal, Lanes.permutation, ← Vector.foldl_toList]

variable [large : Fact (2 ^ 16 < p)]

theorem terminal_twentyFour (hi lo : F p) (ptr : Vector (F p) 3) (cells : Vector (F p) 100) :
    terminal ⟨hi, lo, ptr, 24, cells⟩ = (hi, lo, ptr, decodeState cells) := by
  have v : (24 : F p).val = 24 := ZMod.val_natCast_of_lt (show 24 < p by have := large.out; omega)
  simp [terminal, v, List.drop_of_length_le]

theorem terminal_round {row : Inputs (F p)} (valid : Spec row) (active : row.isReal = 1) :
    terminal (outgoing row) = terminal (incoming row) := by
  obtain ⟨r, index, _, _, step⟩ := active_round valid active
  have hp := large.out
  have k : (r.val : F p).val = r.val := ZMod.val_natCast_of_lt (by omega)
  have succ : ((r.val : F p) + 1).val = r.val + 1 := by
    rw [← Nat.cast_succ, ZMod.val_natCast_of_lt (by omega)]
  have h := List.drop_eq_getElem_cons (l := roundConstants.toList) (i := r.val) (by simp)
  simp only [terminal, incoming, outgoing, index, k, succ, decode_output, step]
  rw [h]
  rfl

/-- Unordered round rows preserve the multiset of final states associated to each call key. -/
theorem terminal_balance (starts stops : Multiset (Message (F p))) (rows : Multiset (Inputs (F p)))
    (active : ∀ row ∈ rows, Spec row ∧ row.isReal = 1)
    (balanced : starts + rows.map outgoing = stops + rows.map incoming) :
    starts.map terminal = stops.map terminal := by
  have eq := congrArg (Multiset.map terminal) balanced
  simp only [Multiset.map_add, Multiset.map_map] at eq
  have cancel : rows.map (terminal ∘ outgoing) = rows.map (terminal ∘ incoming) :=
    Multiset.map_congr rfl fun row hr => terminal_round (active row hr).1 (active row hr).2
  rw [cancel] at eq
  exact add_right_cancel eq

end SP1Clean.Native.Keccak.Permute
