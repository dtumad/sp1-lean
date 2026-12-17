module

public import SP1Clean.Proofs.Operations.BoundaryPayloadPhysical

/-! # Evaluated grouping, chronology and endpoint messages

The three terminal tables expose their complete signed row contents on the raw
verifier arrays. Filtering these lists by channel preserves every disabled site.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit Air.Flat

/-- Both possible outgoing edges use the very next prefix checked by the part row. -/
theorem part_values (env : Environment SP1Field) :
    let r := partComponent.rowInput env
    partComponent.operations.interactionValues env =
      [contributionChannel.pulledIfValue r.active r.receipt,prefixChannel.pulledIfValue r.active r.before,
       prefixChannel.pushedIfValue r.more r.next,summaryChannel.pushedIfValue r.last r.next] := by
  let x := varFromOffset Part (F := SP1Field) 0
  have decode (r : Var Part SP1Field) :
      eval env r.active = (eval env r).active ∧ eval env r.receipt = (eval env r).receipt ∧
      eval env r.before = (eval env r).before ∧ eval env r.more = (eval env r).more ∧
      eval env r.last = (eval env r).last ∧ eval env r.next = (eval env r).next := by
    simp only [Part.active,Part.next,circuit_norm,and_self]
  obtain ⟨active,receipt,prior,more,last,next⟩ := decode x
  rw [Operations.interactionValues,Component.interactions_eq]
  change List.map _ (((partMain x).operations (size Part)).interactions) = _
  rw [part_ledger]
  simp only [List.map_cons,List.map_nil,Channel.eval_pulledIf,Channel.eval_pushedIf,active,receipt,prior,
    more,last,next,x,eval_varFromOffset_valueFromOffset,Component.rowInput]
  rfl

/-- The bounded retirement consumes the exact summary and advances the unpadded cut once. -/
theorem retirement_values (limit : ℕ) (env : Environment SP1Field) :
    let r := (retirementComponent limit).rowInput env
    (retirementComponent limit).operations.interactionValues env =
      [summaryChannel.pulledIfValue r.active r.summary,prefixChannel.pushedIfValue r.active r.start,
       cutChannel.pulledIfValue r.active (r.previousRank,r.change.amounts.before),
       cutChannel.pushedIfValue r.active (r.nextRank,r.change.amounts.after)] := by
  let x := varFromOffset Retirement (F := SP1Field) 0
  have decode (r : Var Retirement SP1Field) :
      eval env r.active = (eval env r).active ∧ eval env r.summary = (eval env r).summary ∧
      eval env r.start = (eval env r).start ∧ eval env (r.previousRank,r.change.amounts.before) =
        ((eval env r).previousRank,(eval env r).change.amounts.before) ∧
      eval env (r.nextRank,r.change.amounts.after) = ((eval env r).nextRank,(eval env r).change.amounts.after) := by
    simp only [Retirement.summary,Retirement.start,circuit_norm,and_self]
    change eval env (#v[0,0,0] : fields 3 (Expression SP1Field)) = (#v[0,0,0] : fields 3 SP1Field)
    simp only [circuit_norm]
  obtain ⟨active,summary,start,prior,next⟩ := decode x
  rw [Operations.interactionValues,Component.interactions_eq]
  change List.map _ (((retirementMain limit x).operations (size Retirement)).interactions) = _
  rw [retirement_ledger]
  simp only [List.map_cons,List.map_nil,Channel.eval_pulledIf,Channel.eval_pushedIf,active,summary,start,prior,
    next,x,eval_varFromOffset_valueFromOffset,Component.rowInput]
  rfl

/-- Both natural endpoint amounts come from the public statement. Only the terminal rank is private. -/
theorem endpoints_values (limit initial final : ℕ) (env : Environment SP1Field) :
    let r := (endpointsComponent limit initial final).rowInput env
    (endpointsComponent limit initial final).operations.interactionValues env =
      [cutChannel.pulledValue (r.1,Address.ofNat final),
       cutChannel.pushedIfValue r.2 (Address.ofNat 0,Address.ofNat initial)] := by
  let x := varFromOffset Endpoints (F := SP1Field) 0
  have decode (r : Var Endpoints SP1Field) :
      eval env (r.1,const (Address.ofNat (p := SP1Prime) final)) = ((eval env r).1,Address.ofNat final) ∧
      eval env r.2 = (eval env r).2 ∧ eval env (const (Address.ofNat (p := SP1Prime) 0),const (Address.ofNat (p := SP1Prime) initial)) =
      (Address.ofNat (p := SP1Prime) 0,Address.ofNat (p := SP1Prime) initial) := by
    simp only [Endpoints,circuit_norm,Vector.map_id',and_self]
  obtain ⟨last,active,origin⟩ := decode x
  rw [Operations.interactionValues,Component.interactions_eq]
  change List.map _ (((endpointsMain limit initial final x).operations (size Endpoints)).interactions) = _
  rw [endpoints_ledger]
  simp only [List.map_cons,List.map_nil,Channel.eval_pulled,Channel.eval_pushedIf,last,active,origin,x,
    eval_varFromOffset_valueFromOffset,Component.rowInput]
  rfl

end SP1Clean.BoundaryPayload
