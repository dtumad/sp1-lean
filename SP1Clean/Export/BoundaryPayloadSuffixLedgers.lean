module

public import SP1Clean.Export.BoundaryPayloadSuffixRows

/-! # Six exact raw ledgers of the signed payload tables

Each projection preserves the original order of every interaction, including
zero gates. Only the two authenticated source ledgers have additional publishers
outside these five tables.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat BoundaryPayload Classical

/-- Select a single installed channel from the actual ordered interactions. -/
@[expose] noncomputable def SuffixRows.ledger (rs : SuffixRows) (initial final : ℕ) (ch : RawChannel SP1Field) :=
  (rs.interactions initial final).filter (fun i => i.channel = ch)

private inductive Port where
  | ram | header | contribution | prefix | summary | cut
  deriving DecidableEq

private def Port.raw : Port → RawChannel SP1Field
  | .ram => ramChannel.toRaw
  | .header => headerChannel.toRaw
  | .contribution => contributionChannel.toRaw
  | .prefix => prefixChannel.toRaw
  | .summary => summaryChannel.toRaw
  | .cut => cutChannel.toRaw

private theorem Port.raw_inj {a b : Port} : a.raw = b.raw ↔ a = b := by
  constructor
  · intro h
    have same := congrArg RawChannel.name h
    cases a <;> cases b <;> first | rfl | contradiction
  · rintro rfl
    rfl

private theorem ram_raw : (ramChannel (p := SP1Prime)).toRaw = Port.ram.raw := rfl
private theorem header_raw : (headerChannel (p := SP1Prime)).toRaw = Port.header.raw := rfl
private theorem contribution_raw : (contributionChannel (p := SP1Prime)).toRaw = Port.contribution.raw := rfl
private theorem prefix_raw : (prefixChannel (p := SP1Prime)).toRaw = Port.prefix.raw := rfl
private theorem summary_raw : (summaryChannel (p := SP1Prime)).toRaw = Port.summary.raw := rfl
private theorem cut_raw : (cutChannel (p := SP1Prime)).toRaw = Port.cut.raw := rfl

private theorem pulledIf_channel {M} [ProvableType M] (ch : Channel SP1Field M) (x : M SP1Field) (g : SP1Field) :
    (ch.pulledIfValue g x).channel = ch.toRaw := rfl
private theorem pushedIf_channel {M} [ProvableType M] (ch : Channel SP1Field M) (x : M SP1Field) (g : SP1Field) :
    (ch.pushedIfValue g x).channel = ch.toRaw := rfl
private theorem pulled_channel {M} [ProvableType M] (ch : Channel SP1Field M) (x : M SP1Field) :
    (ch.pulledValue x).channel = ch.toRaw := rfl

private theorem empty_rows {R M : Type*} (rows : List R) : rows.flatMap (fun _ => ([] : List M)) = [] := by simp

local macro "project_payload" : tactic => `(tactic|
  simp only [SuffixRows.ledger,SuffixRows.interactions,List.filter_append,
    List.filter_flatMap,List.filter_cons,List.filter_nil,pushedIf_channel,pulledIf_channel,pulled_channel,
    ram_raw,header_raw,contribution_raw,prefix_raw,summary_raw,cut_raw,Port.raw_inj,reduceCtorEq,decide_true,decide_false,Bool.false_eq_true,ite_false,ite_true,← List.map_eq_flatMap,empty_rows,List.append_nil,List.nil_append])

variable (rs : SuffixRows) (initial final : ℕ)

/-- The RAM output receiver has one physical pull per row. -/
theorem SuffixRows.ram_ledger : rs.ledger initial final ramChannel.toRaw =
    rs.ram.map fun r => ramChannel.pulledIfValue r.1.active r.1.transfer := by project_payload

/-- Every physical host receiver consumes its original header. -/
theorem SuffixRows.host_ledger : rs.ledger initial final headerChannel.toRaw =
    rs.host.map fun r => headerChannel.pulledIfValue r.active r.header := by project_payload

/-- Signed RAM and host outputs supply the occurrence chosen by every part. -/
theorem SuffixRows.contribution_ledger : rs.ledger initial final contributionChannel.toRaw =
    rs.ram.map (fun r => contributionChannel.pushedIfValue r.1.active r.2) ++
    rs.host.map (fun r => contributionChannel.pushedIfValue r.active r.receipt) ++
    rs.parts.map (fun r => contributionChannel.pulledIfValue r.active r.receipt) := by project_payload

/-- The original order of the pair of private prefix sites in every physical part row. -/
theorem SuffixRows.prefix_ledger : rs.ledger initial final prefixChannel.toRaw =
    rs.parts.flatMap (fun r => [prefixChannel.pulledIfValue r.active r.before,prefixChannel.pushedIfValue r.more r.next]) ++
    rs.retirements.map (fun r => prefixChannel.pushedIfValue r.active r.start) := by project_payload

/-- The last part pays for the complete summary checked by its retirement. -/
theorem SuffixRows.summary_ledger : rs.ledger initial final summaryChannel.toRaw =
    rs.parts.map (fun r => summaryChannel.pushedIfValue r.last r.next) ++
    rs.retirements.map (fun r => summaryChannel.pulledIfValue r.active r.summary) := by project_payload

/-- The physical endpoint pair follows both rank transitions of every padded retirement. -/
theorem SuffixRows.cut_ledger : rs.ledger initial final cutChannel.toRaw =
    rs.retirements.flatMap (fun r => [cutChannel.pulledIfValue r.active (r.previousRank,r.change.amounts.before),
      cutChannel.pushedIfValue r.active (r.nextRank,r.change.amounts.after)]) ++
    [cutChannel.pulledValue (rs.endpoint.1,Address.ofNat final),cutChannel.pushedIfValue rs.endpoint.2 (Address.ofNat 0,Address.ofNat initial)] := by project_payload

end SP1Clean.Export.NativeShard.SpatialReads.Payload
