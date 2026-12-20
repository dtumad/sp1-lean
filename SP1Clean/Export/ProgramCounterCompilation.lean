module

public import SP1Clean.Export.ProgramCounterProjection
public import SP1Clean.Math.SP1Field
import ToClean.Air.TableEvaluation
import ToClean.Air.TableLedgerSlices
import ToClean.Circuit.SubcircuitProjection
public import ToClean.Air.WeightedCounterTable

/-! # Extending a compiled public witness with the independent Program count

The existing verifier's physical ROM supplies every scalar weight. Decorate those same
rows and append the single bounded counter through Clean's canonical data rebinding.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.ProgramCounterInstallation
open Circuit Air.Flat Channels Semantics FixedProgramProvider
local instance : Fact (2 < SP1Prime) := ⟨by decide⟩

variable {P : TypeMap} [ProvableType P] (base : Ensemble SP1Field P) (image : ProgramImage)
  (slot : TableSlot base.tables (Preprocessed.component image)) (w : EnsembleWitness base)

/-- All weighted fetch occurrences of the actual compiler-selected physical ROM, in order. -/
@[expose] def weights : List SP1Field :=
  let rom := slot.table w
  rom.table.map (fun row => (valueFromOffset Preprocessed.Input 0 (rom.environment row)).2)

private theorem row_weight (env : Environment SP1Field) :
    ((Preprocessed.component image).operations.interactionValuesWith programChannel.toRaw env).map Interaction.signedMult =
      [(valueFromOffset Preprocessed.Input 0 env).2] := by
  rw [Preprocessed.program_emission]
  simp only [List.map_singleton,Interaction.signedMult,Channel.emittedValue,Component.rowInput]
  rfl

/-- Reading the populated count column computes the signed weights of the original ROM ledger. -/
theorem weights_eq : weights base image slot w = ((slot.table w).interactionsWith programChannel.toRaw).map Interaction.signedMult := by
  let rom := slot.table w
  have same : rom.component = Preprocessed.component image := slot.table_component w
  let read (r : Array SP1Field) := (valueFromOffset Preprocessed.Input 0 (rom.environment r)).2
  change rom.table.map read = (rom.table.flatMap (fun r => rom.component.operations.interactionValuesWith
    programChannel.toRaw (rom.environment r))).map Interaction.signedMult
  rw [List.map_flatMap,List.map_eq_flatMap]
  apply List.flatMap_congr
  intro row _
  rw [same]
  exact (row_weight image _).symm

/-- Each fixed physical Program row contributes one budget site, including padding. -/
theorem weights_length : (weights base image slot w).length = Preprocessed.height (p := SP1Prime) image := by
  have fixed := (slot.table w).fixed_rows_match
  rw [slot.table_component w] at fixed
  rw [weights,List.length_map]
  exact fixed.1

private theorem capacity (fit : w.InteractionsFit .logUp) : (weights base image slot w).length + 1 < SP1Prime := by
  let ch := (programChannel (p := SP1Prime)).toRaw
  have available : ch ∈ base.channels := by
    apply base.tables_channels _ (List.getElem_mem slot.index.isLt)
    rw [slot.component_eq]
    change ch ∈ (Preprocessed.circuit (p := SP1Prime) image).channels
    rw [Preprocessed.circuit_channels]
    exact List.mem_cons_self
  have inside : ((slot.table w).interactionsWith ch).Sublist (w.interactionsWith ch) := by
    apply List.Sublist.trans _ (List.sublist_append_right _ _)
    apply List.sublist_flatten_of_mem
    exact List.mem_map_of_mem (f := fun t : Table SP1Field => t.interactionsWith ch) (slot.table_mem w)
  have full : (w.interactionsWith ch).length < SP1Prime := of_decide_eq_true (fit ch available)
  have small : (weights base image slot w).length < SP1Prime := by
    rw [weights_eq,List.length_map]
    exact inside.length_le.trans_lt full
  rw [weights_length] at small ⊢
  unfold Preprocessed.height at small ⊢
  split
  · decide
  · rename_i populated
    rw [ite_eq_right populated] at small
    let n := Nat.clog 2 (max (Preprocessed.rows (p := SP1Prime) image).length 32)
    by_cases h : n ≤ 30
    · exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h) _) (by decide)
    · exact False.elim ((Nat.not_lt_of_ge ((by decide : SP1Prime ≤ 2 ^ 31).trans
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 31 ≤ n)))) small)

private def marked := (decoration base image slot).symm.transport w

private theorem marked_ledger :
    (marked base image slot w).interactionsWith (WeightedCounter.channel SP1Field (name base)) =
      (weights base image slot w).map (WeightedCounter.occurrence (name base) .push) := by
  rw [recorded_ledger base image slot]
  let same := decoration base image slot
  let twice := same.transport (marked base image slot w)
  have rows : (slot.table twice).table = (slot.table w).table :=
    (same.rows (marked base image slot w) slot.index).trans
      (same.symm.rows w ⟨slot.index.val,same.length ▸ slot.index.isLt⟩)
  have ledger := Table.interactionsWith_eq_of_rows _ _ programChannel.toRaw rows (by
    rw [slot.table_component twice, slot.table_component w])
  simp only [weights_eq base image slot w,List.map_map,Function.comp_def]
  rw [show (slot.table (same.transport (marked base image slot w))).interactionsWith programChannel.toRaw = _ from ledger]

private theorem budget_registered (limit : ℕ) :
    [WeightedCounter.table (name base) limit (weights base image slot w).sum w.data].map (·.component) =
      [WeightedCounter.component (name base) limit] := rfl

/-- Append the funded counter to the very same compiled rows, recomputing their one
canonical prover-data store. The chosen scalar is the sum of the original ROM counts. -/
def compile (limit : ℕ) : EnsembleWitness (assembly base image slot limit) :=
  (appended base image slot limit).extend (marked base image slot w)
    [WeightedCounter.table (name base) limit (weights base image slot w).sum w.data] (budget_registered base image slot w limit)

/-- Every old channel keeps its ordered interaction list from any table index onward. -/
theorem compile_tail (limit : ℕ) (ch : RawChannel SP1Field) (prior : ch ∈ base.channels) (start : ℕ) :
    ((compile base image slot w limit).tables.drop start).flatMap (·.interactionsWith ch) =
      (w.tables.drop start).flatMap (·.interactionsWith ch) := by
  exact (appended base image slot limit).extend_drop_of_silent (decoration base image slot).symm w
    [WeightedCounter.table (name base) limit (weights base image slot w).sum w.data]
    (budget_registered base image slot w limit) ch prior (suffix_silent base limit ch prior) start

/-- The event-counter attachment reuses the original public input. -/
theorem compile_publicInput (limit : ℕ) : (compile base image slot w limit).publicInput = w.publicInput := by
  rw [compile,Ensemble.AppendedTables.extend_publicInput,marked,Ensemble.SameRows.publicInput]

/-- Decorating the ROM and appending the counter preserve every original physical array. -/
theorem compile_arrays (limit : ℕ) :
    (compile base image slot w limit).tables.map Table.table = w.tables.map Table.table ++
      [(WeightedCounter.table (name base) limit (weights base image slot w).sum w.data).table] := by
  rw [compile,Ensemble.AppendedTables.extend_arrays,marked,Ensemble.SameRows.arrays]
  rfl

/-- The single-row counter appends one to the installed height vector without changing
any existing table height. -/
theorem compile_heights (limit : ℕ) : (compile base image slot w limit).heights = w.heights ++ [1] := by
  rw [compile,Ensemble.AppendedTables.extend_heights,marked,(decoration base image slot).symm.heights]
  rfl

private theorem compiler_ledger (limit : ℕ) (ch : RawChannel SP1Field) :
    (compile base image slot w limit).interactionsWith ch = (marked base image slot w).interactionsWith ch ++
      (WeightedCounter.table (name base) limit (weights base image slot w).sum w.data).interactionsWith ch := by
  unfold compile
  rw [Ensemble.AppendedTables.extend_ledger]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]

/-- The generated counter ledger contains each addition in ROM order and the exact balancing debit. -/
theorem own_ledger (limit : ℕ) :
    (compile base image slot w limit).interactionsWith (WeightedCounter.channel SP1Field (name base)) =
      (weights base image slot w).map (WeightedCounter.occurrence (name base) .push) ++
        [WeightedCounter.occurrence (name base) .pull (weights base image slot w).sum] := by
  rw [compiler_ledger,marked_ledger,WeightedCounter.table_ledger]

/-- Every old signed ledger survives on these same compiled rows. -/
theorem prior_ledger (limit : ℕ) (ch : RawChannel SP1Field) (reg : ch ∈ base.channels) :
    (compile base image slot w limit).interactionsWith ch = w.interactionsWith ch := by
  exact (appended base image slot limit).extend_ledger_of_silent (decoration base image slot).symm w
    [WeightedCounter.table (name base) limit (weights base image slot w).sum w.data]
    (budget_registered base image slot w limit) ch reg (suffix_silent base limit ch reg)

/-- The bounded counter and its ROM decoration preserve a lookup-free package. -/
theorem assembly_lookupFree (limit : ℕ) (free : LookupFree base.tables) :
    LookupFree (assembly base image slot limit).tables := by
  apply ((decoration base image slot).lookupFree free).append
  apply LookupFree.cons _ LookupFree.nil
  apply Component.lookups_eq_nil_of_main
  change ∀ (value : Expression SP1Field) (offset : ℕ), (((WeightedCounter.circuit (p := SP1Prime) (name base) limit).main value).operations offset).lookups = []
  intro value offset
  simp only [WeightedCounter.circuit,WeightedCounter.contribute,Gadgets.BoundedNatural.circuit,
    Gadgets.BoundedNatural.main,Gadgets.ToBits.rangeCheck,Gadgets.toBits,Gadgets.ToBits.main,Gadgets.Equality.main,
    circuit_norm,Operations.lookups]

/-- Constructing the constrained counter requires only the existing physical constraints
and its public bound. It preserves the original verifier's partially funded ledgers too. -/
theorem compile_constraints (limit : ℕ) (free : LookupFree base.tables) (ok : w.Constraints)
    (bounded : (weights base image slot w).sum.val ≤ limit) : (compile base image slot w limit).Constraints := by
  apply (appended base image slot limit).extend_constraints (marked base image slot w) [_] (budget_registered base image slot w limit)
  · exact assembly_lookupFree base image slot limit free
  · exact (decoration base image slot).symm.constraints w ok
  · intro t member
    obtain rfl := List.mem_singleton.mp member
    exact WeightedCounter.table_constraints _ _ _ bounded _

/-- The freshly installed scalar ledger is genuinely balanced at every generated total. -/
theorem compile_counter_balance (limit : ℕ) :
    LogUpBalanced ((compile base image slot w limit).interactionsWith (WeightedCounter.channel SP1Field (name base))) := by
  rw [own_ledger,WeightedCounter.balanced_iff]

/-- A constrained, balanced original witness with a permitted natural ROM total lifts
to raw acceptance. Its complete original capacity suffices for the extra channel. -/
theorem compile_statement (limit : ℕ) (free : LookupFree base.tables) (ok : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) (bounded : (weights base image slot w).sum.val ≤ limit) :
    (assembly base image slot limit).Statement .logUp w.publicInput (compile base image slot w limit).heights := by
  let next := compile base image slot w limit
  have checked := compile_constraints base image slot w limit free ok bounded
  refine ⟨(next.interactionsFit_iff .logUp).mpr ?_,next,rfl,rfl,checked,?_⟩
  · intro ch reg
    rcases List.mem_cons.mp reg with rfl | old
    · rw [show next.interactionsWith _ = _ from own_ledger base image slot w limit]
      apply decide_eq_true
      change ((_ ++ [_]).length < SP1Prime)
      simpa only [List.length_append,List.length_map,List.length_singleton] using capacity base image slot w fit
    · rw [show next.interactionsWith ch = _ from prior_ledger base image slot w limit ch old]
      exact fit ch old
  · intro ch reg
    rcases List.mem_cons.mp reg with rfl | old
    · change LogUpBalanced (next.interactionsWith _)
      exact compile_counter_balance base image slot w limit
    · change LogUpBalanced (next.interactionsWith ch)
      rw [show next.interactionsWith ch = _ from prior_ledger base image slot w limit ch old]
      exact raw ch old

end SP1Clean.Export.ProgramCounterInstallation
