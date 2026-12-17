module

public import SP1Clean.Export.SpatialCumulativeResources
public import SP1Clean.Export.OrderedMemoryErasure
import ToClean.Air.TableEvaluation

/-! # Recovering the original endpoint tables from a spatial witness

The two resource tables, event counter, and two spatial read tables can be removed from
an arbitrary witness. The original 118 ordered tables retain their local constraints
and their complete signed ledgers on every original channel except the WRITE version
channel, where the removed opening rows publish quiet memory versions.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness WriteProbe

local instance : Fact (2 < SP1Prime) := ⟨by decide⟩
variable (ctx : InstalledAssembly.Context)

/-- The common spatial registry before its public event and read-byte counters. -/
@[expose] def projectSpatial (w : EnsembleWitness (withCumulativeResources ctx)) : EnsembleWitness (assembly ctx) :=
  ProgramCounterInstallation.project (assembly ctx) ctx.image (programSlot ctx)
    (CumulativeInstallation.project (withEventCounter ctx) (dispatchSlot ctx) w)

/-- Both counter projections preserve each previously registered signed ledger. -/
theorem projectSpatial_ledger (w : EnsembleWitness (withCumulativeResources ctx)) (ch : RawChannel SP1Field)
    (registered : ch ∈ (assembly ctx).channels) : (projectSpatial ctx w).interactionsWith ch = w.interactionsWith ch :=
  (ProgramCounterInstallation.project_ledger _ _ _ _ ch registered).trans
    (cumulative_ledger ctx w ch (List.mem_cons_of_mem _ registered))

/-- Recover the ordered 118-table witness, undoing the dispatcher and ROM decorations. -/
@[expose] def projectOrdered (w : EnsembleWitness (withCumulativeResources ctx)) :
    EnsembleWitness (OrderedGaps.assembly ctx) := (appended ctx).project (projectSpatial ctx w)

/-- The ordered prefix authenticates the original public header. -/
theorem projectOrdered_header (w : EnsembleWitness (withCumulativeResources ctx)) :
    (projectOrdered ctx w).publicInput = w.publicInput :=
  ((appended ctx).publicInput _).trans ((ProgramCounterInstallation.project_header (assembly ctx) ctx.image
    (programSlot ctx) _).trans (CumulativeInstallation.project_header (withEventCounter ctx) (dispatchSlot ctx) w))

/-- Both counter projections preserve the constraints on all 120 original spatial tables. -/
theorem projectSpatial_constraints (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints) :
    (projectSpatial ctx w).Constraints := by
  have free := spatial_lookupFree ctx
  have eventFree : LookupFree (withEventCounter ctx).tables :=
    ProgramCounterInstallation.assembly_lookupFree (assembly ctx) ctx.image (programSlot ctx) ctx.limits.events free
  exact ProgramCounterInstallation.project_constraints (assembly ctx) ctx.image (programSlot ctx) _ free
    (CumulativeInstallation.project_constraints (withEventCounter ctx) (dispatchSlot ctx) w eventFree checked)

/-- All 118 retained tables satisfy their constraints at their reconstructed witness data. -/
theorem projectOrdered_constraints (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints) :
    (projectOrdered ctx w).Constraints :=
  (appended ctx).constraints _ (OrderedGaps.lookupFree ctx (NativeShard.endpoint_lookup_free ctx))
    (projectSpatial_constraints ctx w checked)

private abbrev words := QuietOpening.source (p := SP1Prime) ctx.source.sail.memory

private theorem extra_silent (ch : RawChannel SP1Field) (old : ch ∈ (NativeShard.assembly ctx).channels)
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
theorem projectOrdered_ledger (w : EnsembleWitness (withCumulativeResources ctx)) (ch : RawChannel SP1Field)
    (old : ch ∈ (NativeShard.assembly ctx).channels) (outside : ch ≠ versionChannel.toRaw) :
    (projectOrdered ctx w).interactionsWith ch = w.interactionsWith ch := by
  have registered : ch ∈ (assembly ctx).channels := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)
  exact ((appended ctx).ledger_of_silent (projectSpatial ctx w) ch (extra_silent ctx ch old outside)).symm.trans
    (projectSpatial_ledger ctx w ch registered)

/-- Recover the original endpoint witness by erasing the three incoming gap-count cells. -/
@[expose] def projectNative (w : EnsembleWitness (withCumulativeResources ctx)) : EnsembleWitness (NativeShard.assembly ctx) :=
  OrderedGaps.erase ctx (projectOrdered ctx w)

/-- The original endpoint header on this projection is the one committed by the spatial witness. -/
theorem projectNative_header (w : EnsembleWitness (withCumulativeResources ctx)) :
    (projectNative ctx w).publicInput = w.publicInput :=
  (OrderedGaps.erase_header ctx _).trans (projectOrdered_header ctx w)

/-- The narrower Memory tables and all other original endpoint tables satisfy their own constraints. -/
theorem projectNative_constraints (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints) :
    (projectNative ctx w).Constraints :=
  OrderedGaps.erase_constraints ctx _ (projectOrdered_constraints ctx w checked)

/-- The endpoint verifier and its original rows retain each signed occurrence outside the
WRITE version protocol. This includes every public, CPU and Memory interaction on those channels. -/
theorem projectNative_ledger (w : EnsembleWitness (withCumulativeResources ctx)) (ch : RawChannel SP1Field)
    (old : ch ∈ (NativeShard.assembly ctx).channels) (outside : ch ≠ versionChannel.toRaw) :
    (projectNative ctx w).interactionsWith ch = w.interactionsWith ch := by
  have other : ch ≠ OrderedMemoryGap.channel.toRaw := by
    rintro rfl
    exact OrderedGaps.fresh ctx (List.mem_map_of_mem (f := RawChannel.name) old)
  exact (OrderedGaps.erase_ledger ctx _ ch other).trans (projectOrdered_ledger ctx w ch old outside)

/-- The quiet opening at its original position after erasing the two resource extensions. -/
@[expose] def spatialOpening : TableSlot (assembly ctx).tables (QuietOpening.component ctx.source.sail.memory) := by
  apply TableSlot.ofGetElem? (i := 118)
  rw [(appended ctx).tables,List.getElem?_append_right (by rw [OrderedGaps.table_count]),OrderedGaps.table_count]
  rfl

/-- Counter projection preserves every original cell of the active and padded opening rows. -/
theorem opening_rows (w : EnsembleWitness (withCumulativeResources ctx)) :
    ((spatialOpening ctx).table (projectSpatial ctx w)).table = ((openingSlot ctx).table w).table := by
  let i : Fin (assembly ctx).tables.length := ⟨118,by rw [table_count]; decide⟩
  let j : Fin (withEventCounter ctx).tables.length := ⟨118,by rw [withEventCounter_count]; decide⟩
  exact (ProgramCounterInstallation.project_rows _ _ (programSlot ctx) _ i).trans
    (CumulativeInstallation.project_rows _ (dispatchSlot ctx) w j)

/-- The endpoint and the actual opening table at slot 118 account for the entire original
channel in order. On the WRITE version channel this retains precisely the extra publications. -/
theorem projectNative_with_opening (w : EnsembleWitness (withCumulativeResources ctx)) (ch : RawChannel SP1Field)
    (old : ch ∈ (NativeShard.assembly ctx).channels) :
    w.interactionsWith ch = (projectNative ctx w).interactionsWith ch ++ ((openingSlot ctx).table w).interactionsWith ch := by
  have ordered : ch ∈ (OrderedGaps.assembly ctx).channels := List.mem_cons_of_mem _ old
  have registered : ch ∈ (assembly ctx).channels := List.mem_cons_of_mem _ ordered
  have off : ch ≠ OrderedMemoryGap.channel.toRaw := by
    rintro rfl
    exact OrderedGaps.fresh ctx (List.mem_map_of_mem (f := RawChannel.name) old)
  rw [← projectSpatial_ledger ctx w ch registered]
  have row := Table.interactionsWith_eq_of_rows _ _ ch (opening_rows ctx w)
    (by rw [(spatialOpening ctx).table_component,(openingSlot ctx).table_component])
  rw [← row,projectNative,OrderedGaps.erase_ledger ctx _ ch off]
  apply (appended ctx).ledger_first (projectSpatial ctx w) ch (spatialOpening ctx)
      (by change 118 = _; rw [OrderedGaps.table_count]) rfl
  intro c used
  obtain rfl := List.mem_singleton.mp used
  change ch ∉ [(words ctx).channel.toRaw]
  exact fun mem => word_channel_absent ctx (List.mem_singleton.mp mem ▸ ordered)

/-- The cumulative spatial verifier retains every registered native endpoint channel. -/
theorem endpoint_registered {ch : RawChannel SP1Field} (old : ch ∈ (NativeShard.assembly ctx).channels) :
    ch ∈ (withCumulativeResources ctx).channels :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old))))

/-- All original endpoint ledgers satisfy the field occurrence limit, including WRITE versions. -/
theorem projectNative_fit (w : EnsembleWitness (withCumulativeResources ctx)) (fit : w.InteractionsFit .logUp) :
    (projectNative ctx w).InteractionsFit .logUp := by
  intro ch old
  have full : (w.interactionsWith ch).length < ComputableRingChar.char SP1Field :=
    of_decide_eq_true (fit ch (endpoint_registered ctx old))
  rw [projectNative_with_opening ctx w ch old,List.length_append] at full
  apply decide_eq_true
  change ((projectNative ctx w).interactionsWith ch).length < ComputableRingChar.char SP1Field
  omega

/-- Every accepting spatial statement yields one common witness with the original checked
endpoint tables, the supplied public header and every original channel in range. Its exact
WRITE version deficit is supplied by the physical opening table on the same witness. -/
theorem endpoint_of_statement {header : SP1PublicIO SP1Field} {heights : List ℕ}
    (accepted : (withCumulativeResources ctx).Statement .logUp header heights) :
    ∃ w : EnsembleWitness (withCumulativeResources ctx), w.publicInput = header ∧ w.heights = heights ∧
      w.Constraints ∧ w.InteractionsFit .logUp ∧ w.Balanced .logUp ∧
      (projectNative ctx w).publicInput = header ∧ (projectNative ctx w).Constraints ∧
      (projectNative ctx w).InteractionsFit .logUp ∧
      (∀ ch ∈ (NativeShard.assembly ctx).channels, ch ≠ versionChannel.toRaw →
        LogUpBalanced ((projectNative ctx w).interactionsWith ch)) ∧
      LogUpBalanced ((projectNative ctx w).interactionsWith versionChannel.toRaw ++
        ((openingSlot ctx).table w).interactionsWith versionChannel.toRaw) := by
  obtain ⟨fits,w,publicInput,size,checked,balanced⟩ := accepted
  have version := endpoint_version_registered ctx
  have fit := w.interactionsFit_of_heights (size ▸ fits)
  refine ⟨w,publicInput,size,checked,fit,balanced,(projectNative_header ctx w).trans publicInput,
    projectNative_constraints ctx w checked,projectNative_fit ctx w fit,?_,?_⟩
  · intro ch old outside
    rw [projectNative_ledger ctx w ch old outside]
    exact balanced ch (endpoint_registered ctx old)
  · rw [← projectNative_with_opening ctx w _ version]
    exact balanced _ (endpoint_registered ctx version)

end SP1Clean.Export.NativeShard.SpatialReads
