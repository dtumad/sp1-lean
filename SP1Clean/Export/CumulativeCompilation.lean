module

public import SP1Clean.Export.CumulativeSoundness
public import SP1Clean.Proofs.Completeness.CumulativeTables
import ToClean.Air.TableLedgerSlices
import ToClean.Circuit.SubcircuitProjection

/-! # Building the complete shared read installation from its original native witness

The embedded dispatcher selects its own active clocks and natural amounts. Generate
the additions at that same physical height, then bind the immutable key and ceiling
and private final value at the sole terminal. All rows share Clean's canonical data.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.CumulativeInstallation
open Circuit Air.Flat CumulativeBudget WriteEffects
attribute [local instance 2000] FiniteField.instDecidableEq
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] {P : TypeMap} [ProvableType P]
  (base : Ensemble (ZMod p) P) (slot : TableSlot base.tables dispatchComponent) (w : EnsembleWitness base)

/-- Genuine clock and unsigned length of each enabled dispatcher row, retaining repeated charges. -/
@[expose] def stamps : List (Stamped p) :=
  ((sourceRows base slot w).filter (fun r => decide (r.2 = 1))).map fun r => (r.1.request.header.clock,Address.toNat r.1.payloadLength)

/-- The exact charged sequence uses at most the original physical dispatcher height. -/
theorem stamps_length : (stamps base slot w).length ≤ (slot.table w).table.length := by
  rw [stamps,List.length_map]
  exact List.length_filter_le .. |>.trans (List.length_map ..).le

theorem sum_stamps : ((stamps base slot w).map Prod.snd).sum = activeReads (readSource base slot w) := by
  simp only [stamps,activeReads,readSource,List.filter_map,List.map_map,Function.comp_def,ReadSource.receipt]

/-- The two concrete new tables funded solely by the original complete WRITE inputs. -/
@[expose] def suffix (limit : ℕ) : List (Table (ZMod p)) :=
  [additionTable (names base) 0 (stamps base slot w) (slot.table w).table.length (stamps_length base slot w) (slot.table w).length_le w.data,
   terminalTable (names base) #v[limit] #v[activeReads (readSource base slot w)] (by decide) w.data]

private theorem suffix_components (limit : ℕ) : (suffix base slot w limit).map (·.component) = extra base #v[limit] (by decide) := rfl

/-- Decorate the source and install both generated tables, rebinding the entire physical
inventory to a single committed prover-data store. -/
@[expose] def compile (limit : ℕ) : EnsembleWitness (assembly base slot #v[limit] (by decide)) :=
  (appended base slot #v[limit] (by decide)).extend ((retained base slot).symm.transport w)
    (suffix base slot w limit) (by exact suffix_components base slot w limit)

/-- Erasing the counters after compilation restores the original canonical witness. -/
theorem project_compile (limit : ℕ) : project base slot (compile base slot w limit) = w :=
  (stage base slot (limits := #v[limit]) (fits := by decide)).project_extend w
    (suffix base slot w limit) (suffix_components base slot w limit)

/-- Every old channel keeps its ordered interaction list from any table index onward. -/
theorem compile_tail (limit : ℕ) (ch : RawChannel (ZMod p)) (prior : ch ∈ base.channels) (start : ℕ) :
    ((compile base slot w limit).tables.drop start).flatMap (·.interactionsWith ch) =
      (w.tables.drop start).flatMap (·.interactionsWith ch) := by
  exact (appended base slot #v[limit] (by decide)).extend_drop_of_silent (retained base slot).symm w
    (suffix base slot w limit) (suffix_components base slot w limit) ch prior (suffix_silent base ch prior) start

theorem compile_header (limit : ℕ) : (compile base slot w limit).publicInput = w.publicInput := rfl

/-- The two resource tables follow the original physical arrays, including every disabled row. -/
theorem compile_arrays (limit : ℕ) :
    (compile base slot w limit).tables.map Table.table = w.tables.map Table.table ++
      (suffix base slot w limit).map Table.table := by
  rw [compile,Ensemble.AppendedTables.extend_arrays,Ensemble.SameRows.arrays]

theorem compile_heights (limit : ℕ) : (compile base slot w limit).heights = w.heights ++ [(slot.table w).table.length,1] := by
  rw [compile,Ensemble.AppendedTables.extend_heights,(retained base slot).symm.heights]
  congr 1
  change [(additionTable _ _ _ _ _ _ _).table.length,(terminalTable _ _ _ _ _).table.length] = _
  rw [additionTable_height,terminalTable_height]

/-- The unchanged prefix and canonical appended tables have identical public and physical
ledger inputs at final data, including the original field occurrences. -/
theorem compile_ledger (limit : ℕ) (ch : RawChannel (ZMod p)) :
    (compile base slot w limit).interactionsWith ch = ((retained base slot).symm.transport w).interactionsWith ch ++
      (suffix base slot w limit).flatMap (·.interactionsWith ch) :=
  Ensemble.AppendedTables.extend_ledger ..

theorem compile_prior (limit : ℕ) (ch : RawChannel (ZMod p)) (old : ch ∈ base.channels) :
    (compile base slot w limit).interactionsWith ch = w.interactionsWith ch :=
  (stage base slot (limits := #v[limit]) (fits := by decide)).extend_ledger w
    (suffix base slot w limit) (suffix_components base slot w limit) ch old

/-- The checked local addition and terminal obligations hold on every actual suffix row. -/
theorem suffix_valid (limit : ℕ) (width : activeReads (readSource base slot w) < 2^48)
    (within : activeReads (readSource base slot w) ≤ limit) :
    ∀ t ∈ suffix base slot w limit, t.Constraints ∧ t.Guarantees := by
  intro t mem
  rcases List.mem_cons.mp mem with rfl | term
  · exact additionTable_valid _ _ _ _ _ _ _ (sum_stamps base slot w ▸ width)
  · obtain rfl := List.mem_singleton.mp term
    apply terminalTable_valid
    · intro i
      fin_cases i
      exact width
    · intro i
      fin_cases i
      exact within

/-- The shared arithmetic consists entirely of literal AIR assertions and channel interactions. -/
theorem extra_lookupFree {n : ℕ} (limits : Vector ℕ n) (fits : n < UInt64.size) : LookupFree (extra base limits fits) := by
  apply LookupFree.cons _ (LookupFree.cons _ LookupFree.nil)
  · apply Component.lookups_eq_nil_of_main
    change ∀ (r : Var Addition (ZMod p)) (off : ℕ), ((additionMain (names base) r).operations off).lookups = []
    intro r off
    simp [additionMain,AddressSum.circuit,AddressSum.main,WordRangeCheck.circuit,
      Gadgets.Equality.main,Operations.lookups,circuit_norm]
  · apply Component.lookups_eq_nil_of_main
    change ∀ (r : Var Terminal (ZMod p)) (off : ℕ), ((terminalMain (names base) r).operations off).lookups = []
    intro r off
    simp [terminalMain,AddressOrder.circuit,AddressOrder.main,WordRangeCheck.circuit,Gadgets.IsZeroField.circuit,
      Gadgets.ToBits.rangeCheck,Gadgets.toBits,Gadgets.ToBits.main,Gadgets.Equality.main,Operations.lookups,circuit_norm]

/-- Every compiled row satisfies its own constraints under the single final data commitment. -/
theorem compile_constraints (limit : ℕ) (free : LookupFree base.tables) (checked : w.Constraints)
    (width : activeReads (readSource base slot w) < 2^48) (within : activeReads (readSource base slot w) ≤ limit) :
    (compile base slot w limit).Constraints := by
  apply Ensemble.AppendedTables.extend_constraints
  · exact ((retained base slot).lookupFree free).append (extra_lookupFree base #v[limit] (by decide))
  · exact (retained base slot).symm.constraints w checked
  · exact fun t m => (suffix_valid base slot w limit width within t m).1

end SP1Clean.Export.CumulativeInstallation
