module

public import SP1Clean.Export.BoundaryPayloadSuffixLedgers
public import SP1Clean.Soundness.BoundaryPayloadCutSources
import ToClean.Air.UnitBalance

/-! # The four signed internal balances enforce every complete retirement cutoff

Private prefix rows may be arbitrarily reordered in the physical tables. Their
Boolean-gated unit ledgers determine the exact multisets of source receipts,
continuing prefixes, terminal summaries and chronological endpoints.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat BoundaryPayload Multiset.RankedGrounding
attribute [local instance 2000] FiniteField.instDecidableEq

/-- Active entries in a table with a native Boolean gate. -/
@[expose] def live {R : Type*} (rows : List R) (gate : R → SP1Field) := rows.filter (fun r => decide (gate r = 1))

private theorem two_producers {M : TypeMap} [ProvableType M] {A B C : Type*} (ch : Channel SP1Field M)
    (as : List A) (ga : A → SP1Field) (ma : A → M SP1Field) (bs : List B) (gb : B → SP1Field) (mb : B → M SP1Field)
    (cs : List C) (gc : C → SP1Field) (mc : C → M SP1Field) (ab : ∀ a ∈ as, IsBool (ga a)) (bb : ∀ b ∈ bs, IsBool (gb b))
    (cb : ∀ c ∈ cs, IsBool (gc c)) (paid : BalancedInteractions
      ((as.map (fun a => ch.pushedIfValue (ga a) (ma a)) ++ bs.map (fun b => ch.pushedIfValue (gb b) (mb b))) ++
        cs.map (fun c => ch.pulledIfValue (gc c) (mc c)))) :
    ((live as ga).map ma ++ (live bs gb).map mb).Perm ((live cs gc).map mc) := by
  let all := as.map (fun a => (ga a,ma a)) ++ bs.map (fun b => (gb b,mb b))
  have bits (x : SP1Field × M SP1Field) (mem : x ∈ all) : IsBool x.1 := by
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨a,m,rfl⟩ := List.mem_map.mp left
      exact ab a m
    · obtain ⟨b,m,rfl⟩ := List.mem_map.mp right
      exact bb b m
  have payment := ch.gated_perm_of_balanced all Prod.fst Prod.snd cs gc mc bits cb
    (by simpa only [all,List.map_append,List.map_map,Function.comp_def] using paid)
  simpa only [live,all,List.filter_append,List.filter_map,List.map_append,List.map_map,Function.comp_def] using payment

private theorem prefix_pairs {A M : Type*} (rs : List A) (before after : A → M) :
    (rs.flatMap (fun r => [before r,after r])).Perm (rs.map after ++ rs.map before) := by
  induction rs with
  | nil => exact .refl _
  | cons r rs ih =>
    simp only [List.flatMap_cons,List.map_cons,List.cons_append,List.nil_append]
    exact ((ih.cons _).cons _).trans ((List.Perm.swap _ _ _).trans (List.perm_middle.symm.cons _))

private theorem active_more (r : BoundaryPayload.Part SP1Field) (good : r.Valid) (more : r.more = 1) : r.active = 1 := by
  obtain ⟨_,last,active,_,_,_,_⟩ := good
  change r.more + r.last = 1
  rcases last with zero | one
  · rw [zero,more,add_zero]
  · rcases active with zero | on_
    · change r.more + r.last = 0 at zero
      rw [one,more] at zero
      have bad := congrArg ZMod.val zero
      change 2 = 0 at bad
      contradiction
    · exact on_

private theorem active_last (r : BoundaryPayload.Part SP1Field) (good : r.Valid) (last : r.last = 1) : r.active = 1 := by
  rcases good.1 with zero | one
  · change r.more + r.last = 1
    rw [zero,last,zero_add]
  · exact active_more r good one

private theorem select_inside {R : Type*} (rows : List R) (whole part : R → SP1Field)
    (yes : ∀ r ∈ rows, part r = 1 → whole r = 1) : live (live rows whole) part = live rows part := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun r m => yes r (List.mem_cons_of_mem _ m))
    by_cases w : whole x = 1 <;> by_cases p : part x = 1
    · simpa [live,w,p] using congrArg (List.cons x) tail
    · simpa [live,w,p] using tail
    · exact False.elim (w (yes x (List.mem_cons_self ..) p))
    · simpa [live,w,p] using tail

/-- The complete signed cutoff law, retaining the actual gate and output of every RAM and host receiver. -/
theorem SuffixRows.receipt_bound (rs : SuffixRows) (limit initial final cut : ℕ) (checked : rs.Checked limit initial final)
    (contrib : BalancedInteractions (rs.ledger initial final contributionChannel.toRaw))
    (prefixes : BalancedInteractions (rs.ledger initial final prefixChannel.toRaw))
    (summaries : BalancedInteractions (rs.ledger initial final summaryChannel.toRaw))
    (cuts : BalancedInteractions (rs.ledger initial final cutChannel.toRaw)) :
    let ram := live rs.ram (fun r => r.1.active)
    let host := live rs.host Host.active
    (initial : ℤ) + ((ram.map Prod.snd ++ host.map Host.receipt).map (Contribution.beforeCut cut)).sum ≤ limit := by
  let parts := live rs.parts BoundaryPayload.Part.active
  let steps := live rs.retirements Retirement.active
  let start : Cut SP1Field := (Address.ofNat 0,Address.ofNat initial)
  let finish : Cut SP1Field := (rs.endpoint.1,Address.ofNat final)
  have partBits r (m : r ∈ rs.parts) := (checked.parts r m).2.2.1
  have stepBits r (m : r ∈ rs.retirements) := (checked.retirements r m).1
  have liveParts r (m : r ∈ parts) : r.Valid ∧ r.active = 1 :=
    ⟨checked.parts r (List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩
  have liveSteps r (m : r ∈ steps) : r.Valid limit ∧ r.active = 1 :=
    ⟨checked.retirements r (List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩
  rw [rs.contribution_ledger] at contrib
  have source := two_producers contributionChannel rs.ram (fun x => x.1.active) Prod.snd rs.host Host.active Host.receipt
    rs.parts BoundaryPayload.Part.active BoundaryPayload.Part.receipt (fun x m => (checked.ram x m).1)
    (fun r m => (checked.host r m).1) partBits contrib
  rw [rs.summary_ledger] at summaries
  have summary := summaryChannel.gated_perm_of_balanced rs.parts BoundaryPayload.Part.last BoundaryPayload.Part.next
    rs.retirements Retirement.active Retirement.summary (fun r m => (checked.parts r m).2.1) stepBits summaries
  rw [rs.prefix_ledger] at prefixes
  let pull (r : BoundaryPayload.Part SP1Field) := prefixChannel.pulledIfValue r.active r.before
  let push (r : BoundaryPayload.Part SP1Field) := prefixChannel.pushedIfValue r.more r.next
  let open_ (r : Retirement SP1Field) := prefixChannel.pushedIfValue r.active r.start
  have reordered := ((prefix_pairs rs.parts pull push).append_right (rs.retirements.map open_)).trans
    List.perm_append_comm
  rw [← List.append_assoc] at reordered
  have paidPrefixes := two_producers prefixChannel rs.retirements Retirement.active Retirement.start rs.parts BoundaryPayload.Part.more
    BoundaryPayload.Part.next rs.parts BoundaryPayload.Part.active BoundaryPayload.Part.before stepBits (fun r m => (checked.parts r m).1)
    partBits (BalancedInteractions.of_perm prefixes reordered)
  have select (p : BoundaryPayload.Part SP1Field → SP1Field) (q : BoundaryPayload.Part SP1Field → Bool)
      (same : ∀ r, q r = true ↔ p r = 1)
      (yes : ∀ r ∈ rs.parts, p r = 1 → r.active = 1) : parts.filter q = live rs.parts p := by
    apply Eq.trans _ (select_inside rs.parts BoundaryPayload.Part.active p yes)
    exact List.filter_congr fun r _ => Bool.eq_iff_iff.mpr ((same r).trans decide_eq_true_eq.symm.to_iff)
  have grouped := combine_prefix_ledgers steps parts liveParts (by
    refine ((List.Perm.refl _).append ((List.Perm.of_eq ?_).map BoundaryPayload.Part.next)).trans paidPrefixes
    apply select BoundaryPayload.Part.more
    · intro r; simp only [decide_eq_true_eq]
    exact fun r m => active_more r (checked.parts r m)) (by
    refine ((List.Perm.of_eq ?_).map BoundaryPayload.Part.next).trans summary
    apply select BoundaryPayload.Part.last
    · intro r; simp only [decide_eq_true_eq]
    exact fun r m => active_last r (checked.parts r m))
  rw [rs.cut_ledger,checked.endpoints.2.1] at cuts
  have reversed : [cutChannel.pulledValue finish,cutChannel.pushedValue start].Perm
      [cutChannel.pushedValue start,cutChannel.pulledValue finish] := .swap _ _ []
  have cutPaid : BalancedInteractions (cutChannel.gatedTransitionLedger start finish rs.retirements Retirement.active Retirement.edge) :=
    BalancedInteractions.of_perm cuts (List.perm_append_comm.trans (reversed.append_right _))
  have path := (cutChannel.gatedTransitionLedger_balanced_iff start finish rs.retirements Retirement.active Retirement.edge stepBits).mp cutPaid
  have endpoints : EndpointBalanced (↑steps) Retirement.edge start finish := by
    exact Multiset.coe_eq_coe.mpr path
  have initialBound := checked.endpoints.1
  have decode : Address.toNat start.2 = initial := Address.toNat_ofNat initial initialBound.1
  simpa only [decode] using sources_before_cut cut limit _ parts steps start finish (fun r m => (liveParts r m).1) liveSteps
    source grouped endpoints (decode ▸ initialBound.2.2.1)

end SP1Clean.Export.NativeShard.SpatialReads.Payload
