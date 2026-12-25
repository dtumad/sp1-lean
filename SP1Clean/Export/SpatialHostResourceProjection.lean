module

public import SP1Clean.Export.SpatialHostResourceBounds
import SP1Clean.Export.SpatialObserverByteRegistry
import SP1Clean.Export.SpatialHintWordCharges
import SP1Clean.Export.CumulativeStatement

/-! # Recovering the execution observer from the two-resource verifier

The original dispatched read source has four Byte occurrences per row. This pays for
the entire one-key read accumulator at the original physical height, including arbitrary
padding. Reconstructing that observer leaves all 121 prior arrays and the header intact.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources
open Circuit Air.Flat CumulativeBudget WriteEffects Semantics

variable (ctx : InstalledAssembly.Context)

include ctx in
private theorem dispatch_width : (dispatchComponent (p := SP1Prime)).channelWidth Channels.byteChannel.toRaw = 4 := by
  let final := ctx.rebasedHintQueue
  have widths := WriteObservationAssembly.observer_byte_widths ctx.image ctx.source ctx.target final
  have sel := congrArg (fun xs : List ℕ => xs[8]?) widths
  exact Option.some.inj sel

private theorem dispatch_room (w : EnsembleWitness (base ctx)) (fit : w.InteractionsFit .logUp) :
    2 * (((dispatchSlot ctx).table w).table.length + 1) < SP1Prime := by
  let t := (dispatchSlot ctx).table w
  have contribution := w.table_cost_le ((dispatchSlot ctx).table_mem w) Channels.byteChannel.toRaw
  rw [w.channelOccurrences_eq_length,(dispatchSlot ctx).table_component,dispatch_width ctx] at contribution
  have bound := of_decide_eq_true (fit Channels.byteChannel.toRaw (List.mem_cons_of_mem _ (spatial_byte_registered ctx)))
  change (w.interactionsWith Channels.byteChannel.toRaw).length < SP1Prime at bound
  change t.length * 4 ≤ _ at contribution
  change 2 * (t.length+1) < SP1Prime
  have prime : 2 < SP1Prime := by decide
  omega

/-- Recover the previous execution observer with its authentic rows, a canonical read
accumulator, and the same public commitment as the two-source verifier. -/
@[expose] def readObserver (w : EnsembleWitness (assembly ctx)) : EnsembleWitness (withCumulativeResources ctx) :=
  CumulativeInstallation.compile (base ctx) (dispatchSlot ctx) (project ctx w) ctx.limits.readBytes

theorem readObserver_header (w : EnsembleWitness (assembly ctx)) : (readObserver ctx w).publicInput = w.publicInput := by
  rw [readObserver, CumulativeInstallation.compile_header]
  exact (stage ctx).header w

attribute [local irreducible] HostResources.assembly SpatialReads.assembly NativeShard.assembly
  WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing

/-- The reconstructed read observer retains every original physical array, including all padding. -/
theorem readObserver_rows (w : EnsembleWitness (assembly ctx)) (i : Fin (base ctx).tables.length) :
    ((readObserver ctx w).tables.map Table.table)[i.val]? = (w.tables.map Table.table)[i.val]? := by
  have cells := (CumulativeInstallation.stage (base ctx) (dispatchSlot ctx)).arrays (readObserver ctx w)
  have prior : CumulativeInstallation.project (base ctx) (dispatchSlot ctx) (readObserver ctx w) = project ctx w :=
    CumulativeInstallation.project_compile _ _ _ _
  change (CumulativeInstallation.project (base ctx) (dispatchSlot ctx) (readObserver ctx w)).tables.map Table.table = _ at cells
  rw [prior] at cells
  have kept := congrArg (fun xs => xs[i.val]?) (cells.symm.trans ((stage ctx).arrays w))
  simpa only [List.getElem?_take_of_lt i.isLt] using kept

/-- Both local validity and all ordered ledgers used by execution soundness hold on the
reconstructed witness. The existing physical Byte inventory gives its occurrence capacity. -/
theorem readObserver_valid (w : EnsembleWitness (assembly ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (funded : w.Balanced .logUp) :
    (readObserver ctx w).Constraints ∧ (readObserver ctx w).InteractionsFit .logUp ∧ (readObserver ctx w).Balanced .logUp := by
  let old := project ctx w
  let slot := dispatchSlot ctx
  let limit := ctx.limits.readBytes
  have bounds := source_bounds ctx w checked fit funded
  have free : LookupFree (base ctx).tables := ProgramCounterInstallation.assembly_lookupFree _ _ _ _ (spatial_lookupFree ctx)
  obtain ⟨ok,room,paid⟩ := (stage ctx).valid w free checked fit funded
  have accepted := CumulativeInstallation.compile_statement (base ctx) slot old limit free ok room paid bounds.readBytes bounds.readWidth bounds.readLimbs (dispatch_room ctx old room)
  have sums := CumulativeInstallation.compile_funded (base ctx) slot old limit ok bounds.readWidth bounds.readLimbs
  refine ⟨CumulativeInstallation.compile_constraints (base ctx) slot old limit free ok bounds.readWidth bounds.readBytes,
    (readObserver ctx w).interactionsFit_of_heights accepted.1,?_⟩
  intro ch m
  rcases List.mem_cons.mp m with rfl | m
  · exact sums.2
  rcases List.mem_cons.mp m with rfl | prior
  · exact sums.1
  · change LogUpBalanced ((CumulativeInstallation.compile (base ctx) slot old limit).interactionsWith ch)
    rw [CumulativeInstallation.compile_prior (base ctx) slot old limit ch prior]
    exact paid ch prior

end SP1Clean.Export.NativeShard.SpatialReads.HostResources
