import SP1Clean.Export.SpatialCumulativeResources

/-! # Projecting the spatial witness to its ordered Memory prefix

The two resource tables, event counter, and two spatial read tables can be removed from
an arbitrary witness. The original 118 ordered tables retain their local constraints
and their complete signed ledgers on every original channel except the WRITE version
channel, where the removed opening rows publish quiet memory versions.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness WriteProbe

private abbrev F := ZMod SP1Prime
local instance : Fact (2 < SP1Prime) := ⟨by decide⟩
variable (ctx : InstalledAssembly.Context)

/-- Recover the ordered 118-table witness, undoing the dispatcher and ROM decorations. -/
def projectOrdered (w : EnsembleWitness (withCumulativeResources ctx)) :
    EnsembleWitness (OrderedGaps.assembly ctx) :=
  (appended ctx).project (ProgramCounterInstallation.project (assembly ctx) ctx.image (programSlot ctx)
    (CumulativeInstallation.project (withEventCounter ctx) (dispatchSlot ctx) w))

/-- The ordered prefix authenticates the original public header. -/
theorem projectOrdered_header (w : EnsembleWitness (withCumulativeResources ctx)) :
    (projectOrdered ctx w).publicInput = w.publicInput :=
  ((appended ctx).publicInput _).trans ((ProgramCounterInstallation.project_header (assembly ctx) ctx.image
    (programSlot ctx) _).trans (CumulativeInstallation.project_header (withEventCounter ctx) (dispatchSlot ctx) w))

/-- All 118 retained tables satisfy their constraints at their reconstructed witness data. -/
theorem projectOrdered_constraints (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints) :
    (projectOrdered ctx w).Constraints := by
  have free := spatial_lookupFree ctx
  have eventFree : LookupFree (withEventCounter ctx).tables :=
    ProgramCounterInstallation.assembly_lookupFree (assembly ctx) ctx.image (programSlot ctx) ctx.limits.events free
  exact (appended ctx).constraints _ (OrderedGaps.lookupFree ctx (NativeShard.endpoint_lookup_free ctx))
    (ProgramCounterInstallation.project_constraints (assembly ctx) ctx.image (programSlot ctx) _ free
      (CumulativeInstallation.project_constraints (withEventCounter ctx) (dispatchSlot ctx) w eventFree checked))

private abbrev words := QuietOpening.source (p := SP1Prime) ctx.source.sail.memory

private theorem extra_silent (ch : RawChannel F) (old : ch ∈ (NativeShard.assembly ctx).channels)
    (outside : ch ≠ versionChannel.toRaw) :
    ∀ c ∈ extra ctx, ch ∉ c.circuit.channels := by
  have ordered : ch ∈ (OrderedGaps.assembly ctx).channels := List.mem_cons_of_mem _ old
  have source : ch ≠ (words ctx).channel.toRaw := fun h => word_channel_absent ctx (h ▸ ordered)
  have gap : ch ≠ OrderedMemoryGap.channel.toRaw := by
    rintro rfl
    exact OrderedGaps.fresh ctx (List.mem_map_of_mem (f := RawChannel.name) old)
  intro c member
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · change ch ∉ [(words ctx).channel.toRaw,OrderedMemoryGap.channel.toRaw,versionChannel.toRaw]
    simp [source,gap,outside]
  · change ch ∉ [(words ctx).channel.toRaw]
    simp [source]

/-- The original channel ledger is identical in physical order, including signed
multiplicities, repeated messages, and inactive padding occurrences. -/
theorem projectOrdered_ledger (w : EnsembleWitness (withCumulativeResources ctx)) (ch : RawChannel F)
    (old : ch ∈ (NativeShard.assembly ctx).channels) (outside : ch ≠ versionChannel.toRaw) :
    (projectOrdered ctx w).interactionsWith ch = w.interactionsWith ch := by
  let cumulative := CumulativeInstallation.project (withEventCounter ctx) (dispatchSlot ctx) w
  let spatial := ProgramCounterInstallation.project (assembly ctx) ctx.image (programSlot ctx) cumulative
  have registered : ch ∈ (assembly ctx).channels := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)
  have counted : ch ∈ (withEventCounter ctx).channels := List.mem_cons_of_mem _ registered
  exact ((appended ctx).ledger_of_silent spatial ch (extra_silent ctx ch old outside)).symm.trans
    ((ProgramCounterInstallation.project_ledger _ _ _ cumulative ch registered).trans (cumulative_ledger ctx w ch counted))

end SP1Clean.Export.NativeShard.SpatialReads
