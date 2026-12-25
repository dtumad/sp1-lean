module

public import SP1Clean.Proofs.Operations.BoundaryPayloadPhysical

/-! # Reading the actual signed source messages of each native receiver

RAM uses the word-population circuit's output at this row. Both host payload
amounts, the timestamp encoding and the gate come from the same row environment.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit Air.Flat

/-- A physical RAM receiver consumes an original word transfer and returns its actual circuit output. -/
theorem ram_values (env : Environment SP1Field) :
    let r := ramComponent.rowInput env
    ramComponent.operations.interactionValues env =
      [ramChannel.pulledIfValue r.active r.transfer,contributionChannel.pushedIfValue r.active (ramComponent.rowOutput env)] := by
  let x := varFromOffset Ram (F := SP1Field) 0
  have decoded (r : Var Ram SP1Field) :
      eval env r.active = (eval env r).active ∧ eval env r.transfer = (eval env r).transfer := by
    simp only [Ram.transfer,ClockParts.high24,ClockParts.low24,circuit_norm,and_self]
  obtain ⟨active,transfer⟩ := decoded x
  rw [Operations.interactionValues,Component.interactions_eq]
  change List.map _ (((ramMain x).operations (size Ram)).interactions) = _
  rw [ram_ledger]
  simp only [List.map_cons,List.map_nil,Channel.eval_pulledIf,Channel.eval_pushedIf,active,transfer,x,
    eval_varFromOffset_valueFromOffset,Component.rowInput]
  rfl

/-- The receiver's original header and issued signed change share the gate, clock and unpadded length. -/
theorem host_values (env : Environment SP1Field) :
    let r := hostComponent.rowInput env
    hostComponent.operations.interactionValues env =
      [headerChannel.pulledIfValue r.active r.header,contributionChannel.pushedIfValue r.active r.receipt] := by
  let x := varFromOffset Host (F := SP1Field) 0
  have decoded (r : Var Host SP1Field) :
      eval env r.active = (eval env r).active ∧ eval env r.receipt = (eval env r).receipt := by
    simp only [Host.receipt,ClockParts.address,circuit_norm,and_self]
  obtain ⟨active,receipt⟩ := decoded x
  have header : eval env x.header = (eval env x).header :=
    (ProvableStruct.Clean.eval_eq_eval env x.header).trans (Host.eval_header env x)
  rw [Operations.interactionValues,Component.interactions_eq]
  change List.map _ (((hostMain x).operations (size Host)).interactions) = _
  rw [host_ledger]
  simp only [List.map_cons,List.map_nil,Channel.eval_pulledIf,Channel.eval_pushedIf,active,header,receipt,x,
    eval_varFromOffset_valueFromOffset,Component.rowInput]
  rfl

end SP1Clean.BoundaryPayload
