module

public import ToClean.Air.EnsembleRelabel
public import ToClean.Air.AppendedTables

/-! # Installing additional physical tables and projecting their witnesses -/

@[expose] public section

open Clean

namespace SP1Clean.Machine

open Air.Flat Circuit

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

theorem ledger (w : EnsembleWitness whole) (ch : RawChannel F) (old : ch ∈ base.channels) :
    (stage.project w).interactionsWith ch = w.interactionsWith ch :=
  (stage.preserved.ledger _ ch (stage.retained ch old)).trans
    (stage.appended.ledger_of_silent w ch (stage.silent ch old)).symm

theorem valid [ComputableRingChar F] (w : EnsembleWitness whole) (free : LookupFree base.tables) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    (stage.project w).Constraints ∧ (stage.project w).InteractionsFit .logUp ∧ (stage.project w).Balanced .logUp := by
  refine ⟨stage.preserved.constraints _ (stage.appended.constraints w (stage.preserved.lookupFree free) checked), ?_, ?_⟩
  · intro ch old
    rw [stage.ledger w ch old]
    exact fit ch (stage.registered old)
  · intro ch old
    rw [stage.ledger w ch old]
    exact raw ch (stage.registered old)

end StageProjection
end SP1Clean.Machine
