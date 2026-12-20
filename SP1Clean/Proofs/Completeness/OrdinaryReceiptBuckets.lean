module

public import SP1Clean.Proofs.Completeness.GeneratedControlState
import SP1Clean.Proofs.Completeness.OrdinaryBucketCapacity
import ToClean.Air.MessageFilter

/-! # Successor receipts in the generated instruction buckets

Each active instruction publishes its actual raw clock and successor PC. Padding
adds one zero-weight occurrence per disabled row, including in control-flow chips.
-/

public section

open Clean

namespace SP1Clean.TraceGen.InstalledInstructionTables
open Air.Flat Circuit Semantics Soundness

/-- Evaluated active successor messages in one physical bucket, in original event order. -/
theorem active_receipts (id : InstructionChipId) (es : List id.Event) (data : ProverData SP1Field) (hint : ProverHint SP1Field) (fit)
    (valid : ∀ e ∈ es, id.Valid e) :
    ((table id es data hint fit).interactionsWith InstructionReceipt.channel.toRaw).filter (fun i => decide (i.mult ≠ 0)) =
      es.map (fun e => InstructionReceipt.channel.pushedValue (RoutedEvent.mk id e).rawPushState.toMessage) := by
  let c := ProtectedOrdinaryReceipt.component (p := SP1Prime) id
  let d := c.inputData (inputs id es) data
  let receipt (i : c.Input SP1Field) :=
    let r := (supportedChipFor id).decodeRow d (c.buildRow i d hint)
    InstructionReceipt.channel.pushedIfValue r.is_real (statePushMessage r)
  have live (e) (used : e ∈ es) : receipt (activeInput id e) = InstructionReceipt.channel.pushedValue (RoutedEvent.mk id e).rawPushState.toMessage := by
    dsimp only [receipt,c]
    rw [active_is_real id e (valid e used) d d hint,GeneratedInstructionView.pushed id e (valid e used) d d hint]
    rfl
  have off : (receipt (paddingInput id)).mult = 0 := padding_inactive id d d hint
  rw [table_receipts]
  change (((inputs id es).map (fun i => c.buildRow i d hint)).map _).filter _ = _
  rw [List.map_map]
  change ((inputs id es).map receipt).filter _ = _
  rw [inputs_eq,List.map_append,List.map_replicate,List.map_map,List.filter_append]
  simp only [Function.comp_def]
  rw [List.map_congr_left (fun e he => live e he)]
  simp [off,Channel.pushedValue]

end SP1Clean.TraceGen.InstalledInstructionTables
