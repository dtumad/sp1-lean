module

public import SP1Clean.Export.SpatialReplayInputs
public import SP1Clean.Export.CheckedLedger
import SP1Clean.Proofs.Operations.WriteChronologyRows

/-! # The final WRITE ticket on the native spatial witness

The public verifier requests the outgoing stream cursor once. The fixed terminal has
exactly one row, whose own constraints force a unit publication of that same cursor.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics WriteEffects WriteObservationAssembly

private theorem observer_ticket {image : ProgramImage} {source target : ExecutionSnapshot}
    {final : HostHintQueue.State SP1Field} (w : EnsembleWitness (WriteObservationAssembly.assembly image source target final))
    (checked : w.Constraints) : CheckedLedger (w.interactionsWith closeChannel.toRaw) 2 := by
  let stop := finalCursor (p := SP1Prime) target.clock (.fromEndpoints source.host target.host)
  let seen := observed w
  let c : TableSlot (preprocessing image source target final).tables (closeComponent source target) := slot image source target final 14
  let t := c.table seen
  have registered : closeChannel.toRaw ∈ WriteObservationAssembly.channels := List.mem_of_getElem? (i := 15) rfl
  have parts := fresh_slots_ledger seen closeChannel.toRaw registered (ne_of_apply_ne RawChannel.name (by decide))
  have uses : selectedSlots source target closeChannel.toRaw = [14] := rfl
  simp only [uses,List.flatMap_cons,List.flatMap_nil,List.append_nil] at parts
  have order : (w.interactionsWith closeChannel.toRaw).Perm (closeChannel.pulledValue stop :: seen.interactionsWith closeChannel.toRaw) := by
    have pub := public_endpoint_perm w closeChannel.toRaw (protocol_installed image source target final _ registered)
    simpa [Channel.pushedValue,Channel.pulledValue,closeChannel,cursorChannel,Channel.toRaw,stop] using pub
  have fixed := t.fixed_rows_match
  have same : t.component = closeComponent source target := c.table_component seen
  rw [same] at fixed
  obtain ⟨row, single⟩ := List.length_eq_one_iff.mp (show t.table.length = 1 from fixed.1)
  have good := c.table_constraints seen ((observed_constraints w).mp checked) row (single ▸ List.mem_cons_self)
  change t.component.operations.ConstraintsHold (t.environment row) at good
  rw [same] at good
  have one : t.interactionsWith closeChannel.toRaw = [closeChannel.pushedValue stop] := by
    rw [Table.interactionsWith,single,List.flatMap_cons,List.flatMap_nil,List.append_nil,same]
    exact close_ticket_at source target _ good
  change seen.interactionsWith closeChannel.toRaw = t.interactionsWith closeChannel.toRaw at parts
  rw [parts,one] at order
  apply CheckedLedger.of_perm _ order
  apply CheckedLedger.of_size_lt (n := 2) rfl (by decide)
  intro msg
  by_cases selected : (toElements stop).toArray = msg <;>
    simp [Channel.pulledValue,Channel.pushedValue,Interaction.signedMult,selected,balanceOf]

private theorem ticket_slot (ctx : InstalledAssembly.Context) : (observer ctx).channels[15]? = some closeChannel.toRaw := rfl

private theorem original_checks (ctx : InstalledAssembly.Context) (w : EnsembleWitness (NativeShard.assembly ctx))
    (checks : w.Constraints) : (projectObserver (declarationsOf w)).Constraints :=
  (declarationLayout ctx).constraints (declarationsOf w) (observer_lookup_free ctx) checks

private theorem original_ticket (ctx : InstalledAssembly.Context) (w : EnsembleWitness (observer ctx))
    (checked : w.Constraints) : CheckedLedger (w.interactionsWith closeChannel.toRaw) 2 :=
  observer_ticket (image := ctx.image) (source := ctx.source) (target := ctx.target)
    (final := ctx.rebasedHintQueue) w checked

/-- Every constrained spatial witness pays the complete WRITE stream-end channel at
its actual two occurrences, including on segments with no WRITE instructions. -/
theorem writeTerminal_funded (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx))
    (checked : w.Constraints) : CheckedLedger (w.interactionsWith closeChannel.toRaw) 2 := by
  let native := projectNative ctx w
  have registered := List.mem_of_getElem? (ticket_slot ctx)
  have earlier : closeChannel.toRaw ∈ (NativeShard.assembly ctx).channels := List.mem_append_left _ (List.mem_append_left _ registered)
  have eq := (observer_ledger ctx native closeChannel.toRaw registered (ne_of_apply_ne RawChannel.name (by decide))).trans
    (projectNative_ledger ctx w closeChannel.toRaw earlier (ne_of_apply_ne RawChannel.name (by decide)))
  have paid := original_ticket ctx _ (original_checks ctx native (projectNative_constraints ctx w checked))
  exact Eq.mp (congrArg (fun xs => CheckedLedger xs 2) eq) paid

end SP1Clean.Export.NativeShard.SpatialReads
