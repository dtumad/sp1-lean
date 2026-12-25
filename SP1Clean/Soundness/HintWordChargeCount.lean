module

public import SP1Clean.Soundness.HintReadCoverage
public import SP1Clean.Math.SP1Field
import ToClean.Air.TableBuild

/-! # Reading the HINT_READ byte charge from committed transfer cells

Physical padding has a zero guard. A real transfer writes one complete little-endian word,
including the mandatory final word of the hint payload.
-/

public section

open Clean hiding Table

namespace SP1Clean.HintWordCharges

open Circuit Air.Flat Soundness

/-- Decode the transfer activity from exactly the committed input cells. -/
@[expose] def active (rows : List (Array SP1Field)) : ℕ :=
  rows.countP fun row => decide ((valueFromOffset HintReadWordChip.RowInput 0
    (Environment.fromArray row (ProverData.empty SP1Field))).2 = 1)

/-- Eight bytes per enabled transfer in either of the two physical components. -/
@[expose] def writeBytes (continuing final : List (Array SP1Field)) : ℕ := 8 * (active continuing + active final)

/-- An inclusive public ceiling in bytes can be checked in whole words, also for a
ceiling smaller than one transfer or not divisible by eight. -/
theorem writeBytes_within_iff (continuing final : List (Array SP1Field)) (limit : ℕ) :
    writeBytes continuing final ≤ limit ↔ active continuing + active final ≤ limit / 8 := by
  unfold writeBytes
  omega

/-- The semantic transfer inventory reads exactly the two physical tables' active cells,
regardless of their prover data. -/
theorem active_tables (continuing final : Table SP1Field) :
    (TransitionView.readIndexedActiveRows HintReadCoverage.variants HintReadCoverage.view [continuing,final]).length =
      active continuing.table + active final.table := by
  have decode (t : Table SP1Field) (last : Bool) (r : Array SP1Field) :
      t.environment r (HintReadCoverage.view last).activity =
        (valueFromOffset HintReadWordChip.RowInput 0 (Environment.fromArray r (ProverData.empty SP1Field))).2 := by
    change t.environment r (varFromOffset HintReadWordChip.RowInput 0).2 = _
    rw [Guarded.eval_activity, eval_varFromOffset_valueFromOffset]
    exact congrArg Prod.snd (ProvableType.valueFromOffset_congr HintReadWordChip.RowInput 0 (fun _ _ => rfl))
  let enabled (r : Bool × Environment SP1Field) := @decide (r.2 (HintReadCoverage.view r.1).activity = 1) (FiniteField.instDecidableEq _ _)
  have one (last : Bool) (t : Table SP1Field) :
      (t.table.map (fun r => (last, t.environment r))).countP enabled = active t.table := by
    rw [List.countP_map]
    apply List.countP_congr
    intro r _
    unfold enabled
    dsimp only [Function.comp_apply]
    exact (iff_of_eq (@decide_eq_true_eq _ (FiniteField.instDecidableEq _ _))).trans ((iff_of_eq (congrArg (· = 1) (decode t last r))).trans (iff_of_eq (@decide_eq_true_eq _ _)).symm)
  change ((TransitionView.readIndexedRows HintReadCoverage.variants [continuing,final]).filter enabled).length = _
  rw [← List.countP_eq_length_filter]
  change ((continuing.table.map (fun r => (false,continuing.environment r))) ++
    ((final.table.map (fun r => (true,final.environment r))) ++ [])).countP enabled = _
  rw [List.append_nil,List.countP_append,one,one]

end SP1Clean.HintWordCharges
