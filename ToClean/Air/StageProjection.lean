/-
Authors: Devon Tuma
-/
module

public import ToClean.Air.EnsembleRelabel
public import ToClean.Air.AppendedBuild
import ToClean.Air.EnsembleCells
import ToClean.Air.TableLedgerSlices

/-! # Installing additional physical tables and projecting their witnesses

An installation can register new channels, decorate earlier tables in place and append a
suffix. Clean's prefix projection alone does not undo the decoration. Combining it with
row-preserving transport recovers the exact prefix heights and every old ledger. This
requires the original checks to be lookup-free when restoring their canonical data.

Remove this extension when Clean supplies this composition of layout changes.
-/

@[expose] public section

open Clean
open Circuit

namespace Clean.Air.Flat.Ensemble

variable {F : Type} [FiniteField F] {Public : TypeMap} [ProvableType Public]

/-- Register fresh channel names in their declared order, ahead of all existing channels. -/
def registerChannels (base : Ensemble F Public) (added : List (RawChannel F))
    (unique : (added.map RawChannel.name).Nodup)
    (fresh : ∀ name ∈ added.map RawChannel.name, name ∉ base.channels.map RawChannel.name) :
    Ensemble F Public :=
  { base with
    channels := added ++ base.channels
    unique_channel_names := by
      rw [List.map_append, List.nodup_append]
      exact ⟨unique, base.unique_channel_names, fun a ha _ hb eq => fresh a ha (eq.symm ▸ hb)⟩
    verifier_channels := fun _ used => List.mem_append_right _ (base.verifier_channels used)
    tables_channels := fun t mem _ used => List.mem_append_right _ (base.tables_channels t mem used) }

/-- Append the physical suffix once all its channels and names have been checked. -/
def appendTables (base : Ensemble F Public) (extra : List (Component F))
    (unique : (extra.map (·.circuit.name)).Nodup)
    (fresh : ∀ name ∈ extra.map (·.circuit.name), name ∉ base.tables.map (·.circuit.name))
    (registered : ∀ t ∈ extra, t.circuit.channels ⊆ base.channels) : Ensemble F Public :=
  { base with
    tables := base.tables ++ extra
    unique_names := by
      rw [List.map_append, List.nodup_append]
      exact ⟨base.unique_names, unique, fun _ ha b hb eq => fresh b hb (eq ▸ ha)⟩
    tables_channels := fun t mem => (List.mem_append.mp mem).elim (base.tables_channels t) (registered t) }

/-- Evidence required to erase a table suffix and restore the original publishers. -/
structure StageProjection (base marked whole : Ensemble F Public)
    (keep : RawChannel F → Prop) (extra : List (Component F)) : Prop where
  preserved : Ensemble.SameRows keep base marked
  appended : Ensemble.AppendedTables marked whole extra
  registered : base.channels ⊆ whole.channels
  retained : ∀ ch ∈ base.channels, keep ch
  silent : ∀ ch ∈ base.channels, ∀ t ∈ extra, ch ∉ t.circuit.channels

namespace StageProjection

variable {base marked whole : Ensemble F Public} {keep : RawChannel F → Prop}
  {extra : List (Component F)} (stage : StageProjection base marked whole keep extra)

/-- Recover the original arrays and restore their publisher roles. -/
def project (w : EnsembleWitness whole) : EnsembleWitness base :=
  stage.preserved.transport (stage.appended.project w)

theorem header (w : EnsembleWitness whole) : (stage.project w).publicInput = w.publicInput :=
  (stage.preserved.publicInput _).trans (stage.appended.publicInput w)

/-- All prefix rows retain their arrays in order, including any padding. -/
theorem rows (w : EnsembleWitness whole) (i : Fin base.tables.length) :
    ((stage.project w).tables[i.val]'(by rw [← EnsembleWitness.same_length]; exact i.isLt)).table =
      (w.tables[i.val]'(by
        rw [← w.same_length]
        exact i.isLt.trans_le (stage.preserved.length.le.trans stage.appended.prefix_length))).table :=
  stage.preserved.project_rows stage.appended w i

/-- The restored inventory is exactly the submitted prefix, in its original order. -/
theorem arrays (w : EnsembleWitness whole) :
    (stage.project w).tables.map Table.table = (w.tables.map Table.table).take base.tables.length := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take, ← EnsembleWitness.same_length,
      Nat.min_eq_left (stage.preserved.length.le.trans stage.appended.prefix_length)]
  · intro i left _
    have bound : i < base.tables.length := by
      simpa only [List.length_map, ← EnsembleWitness.same_length] using left
    simp only [List.getElem_map, List.getElem_take]
    exact stage.rows w ⟨i, bound⟩

/-- Changes of publishers preserve heights, and only the appended tables disappear. -/
theorem heights (w : EnsembleWitness whole) : (stage.project w).heights = w.heights.take base.tables.length := by
  simpa only [EnsembleWitness.heights, List.map_take, List.map_map, Function.comp_def] using
    congrArg (List.map List.length) (stage.arrays w)

/-- Restoring the prefix after an extension recovers the submitted witness. In particular
no independent assumption on the prover data of the suffix is needed. -/
theorem project_extend (w : EnsembleWitness base) (suffix : List (Table F))
    (registered : suffix.map Table.component = extra) :
    stage.project (stage.appended.extend (stage.preserved.symm.transport w) suffix registered) = w := by
  apply EnsembleWitness.eq_of_cells
  · rw [stage.header, stage.appended.extend_publicInput, stage.preserved.symm.publicInput]
  · rw [stage.arrays, stage.appended.extend_arrays, stage.preserved.symm.arrays,
      w.same_length, ← List.length_map (f := Table.table) (as := w.tables), List.take_left]

theorem ledger (w : EnsembleWitness whole) (ch : RawChannel F) (old : ch ∈ base.channels) :
    (stage.project w).interactionsWith ch = w.interactionsWith ch :=
  (stage.preserved.ledger _ ch (stage.retained ch old)).trans
    (stage.appended.ledger_of_silent w ch (stage.silent ch old)).symm

/-- A compiler can append any well-registered suffix without changing an old ledger. -/
theorem extend_ledger (w : EnsembleWitness base) (suffix : List (Table F))
    (registered : suffix.map Table.component = extra) (ch : RawChannel F) (old : ch ∈ base.channels) :
    (stage.appended.extend (stage.preserved.symm.transport w) suffix registered).interactionsWith ch =
      w.interactionsWith ch :=
  stage.appended.extend_ledger_of_silent stage.preserved.symm w suffix registered ch
    (stage.retained ch old) (stage.silent ch old)

theorem constraints (w : EnsembleWitness whole) (free : LookupFree base.tables) (checked : w.Constraints) :
    (stage.project w).Constraints :=
  stage.preserved.constraints _ (stage.appended.constraints w (stage.preserved.lookupFree free) checked)

variable {mode : Balance F}

theorem fit (w : EnsembleWitness whole) (sized : w.InteractionsFit mode) : (stage.project w).InteractionsFit mode := by
  intro ch old
  rw [stage.ledger w ch old]
  exact sized ch (stage.registered old)

theorem balance (w : EnsembleWitness whole) (raw : w.Balanced mode) : (stage.project w).Balanced mode := by
  intro ch old
  rw [stage.ledger w ch old]
  exact raw ch (stage.registered old)

theorem valid (w : EnsembleWitness whole) (free : LookupFree base.tables) (checked : w.Constraints)
    (sized : w.InteractionsFit mode) (raw : w.Balanced mode) :
    (stage.project w).Constraints ∧ (stage.project w).InteractionsFit mode ∧ (stage.project w).Balanced mode :=
  ⟨stage.constraints w free checked, stage.fit w sized, stage.balance w raw⟩

include stage in
/-- Restore the original raw statement over the same public input at the submitted prefix heights. -/
theorem statement (free : LookupFree base.tables) {input : Public F} {sizes : List ℕ}
    (accepted : whole.Statement mode input sizes) :
    base.Statement mode input (sizes.take base.tables.length) := by
  obtain ⟨sized, w, publicAt, rfl, checked, paid⟩ := accepted
  obtain ⟨ok, room, balanced⟩ := stage.valid w free checked ((w.interactionsFit_iff mode).mp sized) paid
  rw [← stage.heights w]
  exact ⟨((stage.project w).interactionsFit_iff mode).mpr room, stage.project w,
    (stage.header w).trans publicAt, rfl, ok, balanced⟩

end StageProjection
end Clean.Air.Flat.Ensemble
