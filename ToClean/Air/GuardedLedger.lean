module

public import ToClean.Air.GuardedDemandTable
public import ToClean.Air.UnitBalance
public import ToClean.Air.MessageFilter
public import ToClean.Circuit.EmittedInteraction

/-! # Exact signed field sums for unit-demand table padding

Clean's guarded demand rows preserve their physical padding occurrences. Within a per-message
LogUp sum their zero multiplicities leave just the chronologically populated unit rows.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.WitnessGeneration

open Circuit

variable {F : Type} [FiniteField F] {I : Type} [Zero I]

/-- A repeated row contributes zero to this signed sum. Its occurrences can still
matter for interaction counts and bounds on field wraparound. -/
theorem balanceOf_padding {F : Type} [FiniteField F] {R : Type*} (n : ℕ) (padding : R)
    (emit : R → List (Interaction F)) (msg : Array F) (inactive : balanceOf (emit padding) msg = 0) :
    balanceOf ((List.replicate n padding).flatMap emit) msg = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [List.replicate_succ, List.flatMap_cons, balanceOf_append, inactive, ih, add_zero]

/-- A demand table with a zero-weight padding row has the same signed sum on this
message as its active prefix. The physical ledger may still be longer. -/
theorem demandRows_balanceOf {F : Type} [FiniteField F] {R : Type*} (rows : List R) (padding : R)
    (emit : R → List (Interaction F)) (msg : Array F) (inactive : balanceOf (emit padding) msg = 0) :
    balanceOf ((demandRows rows padding).flatMap emit) msg = balanceOf (rows.flatMap emit) msg := by
  rw [demandRows, List.flatMap_append, balanceOf_append, balanceOf_padding _ padding emit msg inactive, add_zero]

/-- Removing disabled padding preserves the signed field sum of any row emission with
zero total contribution at its disabled input. -/
theorem guardedRows_balanceOf (rows : List I) (values : I × F → List (Interaction F))
    (msg : Array F) (inactive : balanceOf (values 0) msg = 0) :
    balanceOf ((guardedRows rows).flatMap values) msg = balanceOf (rows.flatMap (fun r => values (r, 1))) msg := by
  simp only [guardedRows, demandRows_balanceOf _ _ values msg inactive, List.flatMap_map]

variable {M : TypeMap} [ProvableType M]

theorem guarded_push_sum (ch : Channel F M) (rows : List I) (record : I → M F) (msg : Array F) :
    balanceOf ((guardedRows rows).map (fun r => ch.pushedIfValue r.2 (record r.1))) msg =
      balanceOf ((rows.map record).map ch.pushedValue) msg := by
  have cut := guardedRows_balanceOf rows (fun r => [ch.pushedIfValue r.2 (record r.1)]) msg (by
    rw [balanceOf_cons]
    simp [Interaction.signedMult, Channel.pushedIfValue, balanceOf]
    exact ite_self 0)
  simpa only [← List.map_eq_flatMap, List.map_map, Function.comp_def, Channel.pushedValue, Channel.pulledValue, Channel.pushedIfValue, Channel.pulledIfValue] using cut

theorem guarded_pull_sum (ch : Channel F M) (rows : List I) (record : I → M F) (msg : Array F) :
    balanceOf ((guardedRows rows).map (fun r => ch.pulledIfValue r.2 (record r.1))) msg =
      balanceOf ((rows.map record).map ch.pulledValue) msg := by
  have cut := guardedRows_balanceOf rows (fun r => [ch.pulledIfValue r.2 (record r.1)]) msg (by
    rw [balanceOf_cons]
    simp [Interaction.signedMult, Channel.pulledIfValue, balanceOf])
  simpa only [← List.map_eq_flatMap, List.map_map, Function.comp_def, Channel.pushedValue, Channel.pulledValue, Channel.pushedIfValue, Channel.pulledIfValue] using cut

/-- Applying the guard to an arbitrary counted sender retains its complete physical ledger and
contributes exactly the original unpadded counted emissions to every signed sum. -/
theorem guarded_emit_sum (ch : Channel F M) (rows : List I) (count : I → F) (record : I → M F) (msg : Array F) :
    balanceOf ((guardedRows rows).map (fun r => ch.emittedValue (r.2*count r.1) (record r.1))) msg =
      balanceOf (rows.map (fun r => ch.emittedValue (count r) (record r))) msg := by
  have cut := guardedRows_balanceOf rows (fun r => [ch.emittedValue (r.2*count r.1) (record r.1)]) msg (by
    rw [balanceOf_cons]
    simp [Interaction.signedMult,Channel.emittedValue,balanceOf])
  simpa only [← List.map_eq_flatMap,one_mul] using cut

end Clean.Air.Flat.WitnessGeneration

/-- Matched typed unit messages have zero raw field sum for every payload. -/
theorem Clean.Channel.logUp_unit_of_perm {F : Type} [FiniteField F] {M : TypeMap} [ProvableType M]
    (ch : Channel F M) {puts gets : List (M F)} (paired : puts.Perm gets) :
    LogUpBalanced (puts.map ch.pushedValue ++ gets.map ch.pulledValue) := by
  apply ((ch.balanced_unit_iff puts gets).mpr paired).logUp_of_isBool
  intro i member
  rcases List.mem_append.mp member with put | get
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp put
    exact Or.inr rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp get
    exact Or.inr rfl
