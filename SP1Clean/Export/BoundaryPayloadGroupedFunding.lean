module

public import SP1Clean.Export.BoundaryPayloadCompiledRows
public import SP1Clean.Export.BoundaryPayloadInteriorBalance
import SP1Clean.Proofs.Completeness.BoundaryPayloadTapeLedgers
import ToClean.Air.GatedFunding
import ToClean.Air.MessageFilter

/-! # Paying the signed grouping channels from the constructed padded rows

The two source streams, each intermediate prefix and the two cut endpoints keep
their original physical multiplicities. Only the proof of their field sum filters
disabled sites.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat WitnessGeneration BoundaryPayload
private def selected {R : Type*} (xs : List R) (gate : R → SP1Field) := xs.filter (fun r => gate r = 1)

attribute [local instance 2000] FiniteField.instDecidableEq

private theorem padded_filter {A : Type*} (rows : List A) (pad : A) (gate : A → SP1Field) (zero : gate pad = 0) :
    live (demandRows rows pad) gate = live rows gate := by
  unfold demandRows live
  rw [List.filter_append]
  have erase (n : ℕ) : (List.replicate n pad).filter (fun a => decide (gate a = 1)) = [] := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.filter_cons,zero,zero_ne_one,decide_false,Bool.false_eq_true,ite_false,ih]
  rw [erase,List.append_nil]

/-- Filtering a native activity gate recovers every real row and removes exactly its disabled padding. -/
theorem padded_active {A : Type*} (rows : List A) (pad : A) (gate : A → SP1Field) (zero : gate pad = 0)
    (one : ∀ a ∈ rows, gate a = 1) : live (demandRows rows pad) gate = rows := by
  rw [padded_filter rows pad gate zero]
  exact List.filter_eq_self.mpr (fun a mem => decide_eq_true (one a mem))

private theorem pair_order {A M : Type*} (rs : List A) (before after : A → M) :
    (rs.flatMap (fun r => [before r,after r])).Perm (rs.map after ++ rs.map before) := by
  apply List.Perm.trans _ List.perm_append_comm
  simpa only [← List.map_eq_flatMap] using (List.map_append_flatMap_perm rs before (fun r => [after r])).symm

private theorem two_sources {M : TypeMap} [ProvableType M] {A B C : Type*} (ch : Channel SP1Field M)
    (as : List A) (ga : A → SP1Field) (ma : A → M SP1Field) (bs : List B) (gb : B → SP1Field) (mb : B → M SP1Field)
    (cs : List C) (gc : C → SP1Field) (mc : C → M SP1Field) (ab : ∀ a ∈ as, IsBool (ga a)) (bb : ∀ b ∈ bs, IsBool (gb b))
    (cb : ∀ c ∈ cs, IsBool (gc c))
    (same : ((live as ga).map ma ++ (live bs gb).map mb).Perm ((live cs gc).map mc)) :
    LogUpBalanced ((as.map (fun a => ch.pushedIfValue (ga a) (ma a)) ++ bs.map (fun b => ch.pushedIfValue (gb b) (mb b))) ++
      cs.map (fun c => ch.pulledIfValue (gc c) (mc c))) := by
  let all := as.map (fun a => (ga a,ma a)) ++ bs.map (fun b => (gb b,mb b))
  have bits (x : SP1Field × M SP1Field) (mem : x ∈ all) : IsBool x.1 := by
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨a,m,rfl⟩ := List.mem_map.mp left
      exact ab a m
    · obtain ⟨b,m,rfl⟩ := List.mem_map.mp right
      exact bb b m
  have pay := ch.gated_logUp_of_perm all Prod.fst Prod.snd cs gc mc bits cb (by
    simpa only [live,all,List.filter_append,List.filter_map,List.map_append,List.map_map,Function.comp_def] using same)
  simpa only [all,List.map_append,List.map_map,Function.comp_def] using pay

private theorem tape_parts {gs : List RetirementGroup} (l rank initial final : ℕ) (tape : TapeValid l rank initial final gs) :
    ∀ r ∈ gs.flatMap RetirementGroup.parts, r.Valid ∧ r.active = 1 := by
  induction gs generalizing rank initial with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨good,_,_,next⟩ := tape
    intro r mem
    rcases List.mem_append.mp mem with first | later
    · exact ⟨g.parts_valid good r first,compileParts_active 0 0 0 g.receipts r first⟩
    · exact ih _ _ next _ later

private theorem live_same {R : Type*} (xs : List R) (gate : R → SP1Field) :
    selected xs gate = live xs gate := by
  apply List.filter_congr
  exact fun _ _ => Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq])

/-- All four private channel payments, on every concrete generated table position. -/
theorem Inputs.grouped_funding (ctx : InstalledAssembly.Context) (input : Inputs) (valid : input.Valid ctx)
    (ramLive : ∀ r ∈ input.ram, r.active = 1) (hostLive : ∀ r ∈ input.host, r.active = 1)
    (receipts : (input.groups.flatMap RetirementGroup.receipts).Perm (input.ram.map Ram.measured ++ input.host.map Host.receipt)) :
    let rs := input.encoded
    let i := ctx.source.resources .boundaryBytes
    let f := ctx.target.resources .boundaryBytes
    LogUpBalanced (rs.ledger i f contributionChannel.toRaw) ∧ LogUpBalanced (rs.ledger i f prefixChannel.toRaw) ∧
      LogUpBalanced (rs.ledger i f summaryChannel.toRaw) ∧ LogUpBalanced (rs.ledger i f cutChannel.toRaw) := by
  let rs := input.encoded
  let ps := input.parts
  let steps := compileRetirements 0 input.groups
  let opens : Cut SP1Field := (Address.ofNat 0,Address.ofNat (ctx.source.resources .boundaryBytes))
  let stops : Cut SP1Field := (rs.endpoint.1,Address.ofNat (ctx.target.resources .boundaryBytes))
  have parts := tape_parts _ _ _ _ valid.tape
  have ret := compileRetirements_valid _ _ _ _ _ valid.tape
  have realParts := padded_active ps BoundaryPayload.Part.padding BoundaryPayload.Part.active BoundaryPayload.Part.padding_gates.1 (fun r m => (parts r m).2)
  have realSteps := padded_active steps Retirement.padding Retirement.active Retirement.padding_inactive (fun r m => (ret r m).2)
  have partYes : ∀ r ∈ rs.parts, r.Valid := demandRows_all ps _ _ (fun r m => (parts r m).1) BoundaryPayload.Part.padding_valid
  have stepYes : ∀ r ∈ rs.retirements, IsBool r.active := demandRows_all steps _ _ (fun r m => (ret r m).1.1) (Or.inl Retirement.padding_inactive)
  have partBits (r) (m : r ∈ rs.parts) := (partYes r m).2.2.1
  have prefixPay := tape_prefix_ledgers input.groups _ _ _ _ valid.tape
  have more : live rs.parts BoundaryPayload.Part.more = selected ps BoundaryPayload.Part.more := by
    rw [live_same ps]
    exact padded_filter ps _ _ BoundaryPayload.Part.padding_gates.2.1
  have last : live rs.parts BoundaryPayload.Part.last = selected ps BoundaryPayload.Part.last := by
    rw [live_same ps]
    exact padded_filter ps _ _ BoundaryPayload.Part.padding_gates.2.2
  have realRam : (live rs.ram (fun r => r.1.active)).map Prod.snd = input.ram.map Ram.measured := by
    change (((demandRows input.ram Ram.padding).map (fun r => (r,r.measured))).filter _).map Prod.snd = _
    simp only [List.filter_map,List.map_map,Function.comp_def]
    exact congrArg (List.map Ram.measured) (padded_active _ Ram.padding Ram.active Ram.padding_inactive ramLive)
  have realHost : live rs.host Host.active = input.host := padded_active _ Host.padding Host.active Host.padding_inactive hostLive
  have ramBits (x : Ram SP1Field × Contribution SP1Field) (m : x ∈ rs.ram) : IsBool x.1.active := by
    change x ∈ (demandRows input.ram Ram.padding).map (fun r => (r,r.measured)) at m
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
    exact demandRows_all input.ram Ram.padding (fun r => IsBool r.active) (fun r m => (valid.ram r m).1) Ram.padding_valid.1 r mr
  have hostBits (r) (m : r ∈ rs.host) : IsBool r.active :=
    demandRows_all input.host Host.padding (fun r => IsBool r.active) (fun r m => (valid.host r m).1) Host.padding_valid.1 _ m
  refine ⟨?_,?_,?_,?_⟩
  · rw [SuffixRows.contribution_ledger]
    apply two_sources contributionChannel rs.ram (fun r => r.1.active) Prod.snd rs.host Host.active Host.receipt rs.parts
      BoundaryPayload.Part.active BoundaryPayload.Part.receipt ramBits hostBits partBits
    rw [realRam,realHost]
    change (List.Perm (input.ram.map Ram.measured ++ input.host.map Host.receipt) ((live (demandRows ps BoundaryPayload.Part.padding) BoundaryPayload.Part.active).map BoundaryPayload.Part.receipt))
    rw [realParts]
    exact receipts.symm.trans (List.Perm.of_eq (tape_receipts input.groups).symm)
  · rw [SuffixRows.prefix_ledger]
    let pull (r : BoundaryPayload.Part SP1Field) := prefixChannel.pulledIfValue r.active r.before
    let push (r : BoundaryPayload.Part SP1Field) := prefixChannel.pushedIfValue r.more r.next
    let op (r : Retirement SP1Field) := prefixChannel.pushedIfValue r.active r.start
    have rearranged := ((pair_order rs.parts pull push).append_right (rs.retirements.map op)).trans List.perm_append_comm
    rw [← List.append_assoc] at rearranged
    intro msg
    rw [balanceOf_perm rearranged]
    refine two_sources prefixChannel rs.retirements Retirement.active Retirement.start rs.parts BoundaryPayload.Part.more BoundaryPayload.Part.next rs.parts
      BoundaryPayload.Part.active BoundaryPayload.Part.before stepYes (fun r m => (partYes r m).1) partBits ?_ msg
    rw [more]
    change (((live (demandRows steps Retirement.padding) Retirement.active).map _ ++ _).Perm ((live (demandRows ps BoundaryPayload.Part.padding) BoundaryPayload.Part.active).map _))
    rw [realSteps,realParts]
    exact prefixPay.1
  · rw [SuffixRows.summary_ledger]
    refine summaryChannel.gated_logUp_of_perm _ _ _ _ _ _ (fun r m => (partYes r m).2.1) stepYes ?_
    change ((live rs.parts BoundaryPayload.Part.last).map _).Perm ((live (demandRows steps Retirement.padding) Retirement.active).map _)
    rw [last,realSteps]
    exact List.Perm.of_eq prefixPay.2
  · rw [SuffixRows.cut_ledger]
    have reversal : [cutChannel.pulledValue stops,cutChannel.pushedValue opens].Perm [cutChannel.pushedValue opens,cutChannel.pulledValue stops] :=
      .swap _ _ []
    have pay := (cutChannel.gatedTransitionLedger_balanced_iff opens stops rs.retirements Retirement.active Retirement.edge stepYes).mpr (by
      change (opens :: (live (demandRows steps Retirement.padding) Retirement.active).map _).Perm (stops :: (live (demandRows steps Retirement.padding) Retirement.active).map _)
      rw [realSteps]
      exact compileRetirements_edges _ _ _ _ _ valid.tape)
    have funded := pay.logUp_of_isBool (by
      intro x member
      rcases List.mem_append.mp member with fixed | tail
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at fixed
        rcases fixed with rfl | rfl <;> exact Or.inr rfl
      · obtain ⟨r,m,atRow⟩ := List.mem_flatMap.mp tail
        simp only [List.mem_cons,List.not_mem_nil,or_false] at atRow
        rcases atRow with rfl | rfl <;> exact stepYes r m)
    intro msg
    exact (balanceOf_perm (List.perm_append_comm.trans (reversal.append_right _))).trans (funded msg)

end SP1Clean.Export.NativeShard.SpatialReads.Payload
