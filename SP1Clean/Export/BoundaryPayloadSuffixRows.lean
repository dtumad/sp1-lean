module

public import SP1Clean.Export.BoundaryPayloadInternalLedgers
import SP1Clean.Proofs.Operations.BoundaryPayloadRowChecks
import SP1Clean.Proofs.Operations.BoundaryPayloadCutValues
import SP1Clean.Proofs.Operations.BoundaryPayloadSourceValues

/-! # Evaluated physical rows of the signed payload verifier

The RAM population is the actual circuit output at each physical row. The
remaining inputs include every disabled position, and the endpoint rank is read
from its unique preallocated row.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat BoundaryPayload

/-- All private physical rows after the original signed publishers, prior to gate filtering. -/
structure SuffixRows where
  /-- Physical RAM receiver inputs paired with the contribution output of each row. -/
  ram : List (Ram SP1Field × Contribution SP1Field)
  /-- Physical HINT_READ and WRITE receiver rows, including disabled padding. -/
  host : List (Host SP1Field)
  /-- Per-receipt rows that accumulate the consumed and produced bytes of each retirement. -/
  parts : List (BoundaryPayload.Part SP1Field)
  /-- Rows applying each retirement's accumulated change to the live byte count. -/
  retirements : List (Retirement SP1Field)
  /-- Final retirement rank and gate read from the single endpoint row. -/
  endpoint : Endpoints SP1Field

/-- Actual interactions in the order in which the appended tables issue them. -/
@[expose] def SuffixRows.interactions (rs : SuffixRows) (initial final : ℕ) : List (Interaction SP1Field) :=
  rs.ram.flatMap (fun r => [ramChannel.pulledIfValue r.1.active r.1.transfer,contributionChannel.pushedIfValue r.1.active r.2]) ++
  rs.host.flatMap (fun r => [headerChannel.pulledIfValue r.active r.header,contributionChannel.pushedIfValue r.active r.receipt]) ++
  rs.parts.flatMap (fun r => [contributionChannel.pulledIfValue r.active r.receipt,prefixChannel.pulledIfValue r.active r.before,
    prefixChannel.pushedIfValue r.more r.next,summaryChannel.pushedIfValue r.last r.next]) ++
  rs.retirements.flatMap (fun r => [summaryChannel.pulledIfValue r.active r.summary,prefixChannel.pushedIfValue r.active r.start,
    cutChannel.pulledIfValue r.active (r.previousRank,r.change.amounts.before),cutChannel.pushedIfValue r.active (r.nextRank,r.change.amounts.after)]) ++
  [cutChannel.pulledValue (rs.endpoint.1,Address.ofNat final),cutChannel.pushedIfValue rs.endpoint.2 (Address.ofNat 0,Address.ofNat initial)]

/-- Locally checked meaning of every decoded physical row, including disabled rows. -/
structure SuffixRows.Checked (rs : SuffixRows) (limit initial final : ℕ) : Prop where
  ram : ∀ x ∈ rs.ram, IsBool x.1.active ∧ x.1.clock.Bounded ∧ x.1.prior.isU64 ∧ x.1.next.isU64 ∧
    x.2 = x.1.receipt (WordCount.count x.1.prior.toBitVec64) (WordCount.count x.1.next.toBitVec64)
  host : ∀ r ∈ rs.host, r.Valid
  parts : ∀ r ∈ rs.parts, r.Valid
  retirements : ∀ r ∈ rs.retirements, r.Valid limit
  endpoints : EndpointsFit limit initial final ∧ rs.endpoint.2 = 1 ∧ Address.Bounded rs.endpoint.1

private def decoded {R : Type} (t : Table SP1Field) (read : Environment SP1Field → R) : List R :=
  t.table.map fun row => read (t.environment row)

private theorem decoded_checked {R : Type} {c : Component SP1Field} (t : Table SP1Field) (same : t.component = c)
    (checked : t.Constraints) (read : Environment SP1Field → R) (P : R → Prop)
    (sound : ∀ env, c.operations.ConstraintsHold env → P (read env)) : ∀ r ∈ decoded t read, P r := by
  intro r mem
  obtain ⟨row,member,rfl⟩ := List.mem_map.mp mem
  exact sound _ (same ▸ checked row member)

private theorem decoded_ledger {R : Type} {c : Component SP1Field} (t : Table SP1Field) (same : t.component = c)
    (read : Environment SP1Field → R) (values : R → List (Interaction SP1Field))
    (evals : ∀ env, c.operations.interactionValues env = values (read env)) :
    t.interactions = (decoded t read).flatMap values := by
  simp only [Table.interactions,decoded,List.flatMap_map,same]
  exact List.flatMap_congr fun row _ => evals (t.environment row)

open Classical in
private theorem flatten (ts : List (Table SP1Field)) (ch : RawChannel SP1Field) :
    ts.flatMap (·.interactionsWith ch) = (ts.flatMap Table.interactions).filter (fun m => m.channel = ch) := by
  classical
  rw [List.filter_flatMap]
  exact List.flatMap_congr fun t _ => t.interactionsWith_eq_filter

variable (ctx : InstalledAssembly.Context)
attribute [local irreducible] HintPeaks.assembly marked assembly

/-- Decode the same physical payload tables once for all six ledger projections. -/
theorem suffix_rows (w : EnsembleWitness (assembly ctx)) (valid : w.Constraints) :
    ∃ rs : SuffixRows, rs.Checked ctx.limits.boundaryBytes (ctx.source.resources .boundaryBytes) (ctx.target.resources .boundaryBytes) ∧
      ∀ ch, letI := Classical.decEq (RawChannel SP1Field)
        (w.tables.drop (marked ctx).tables.length).flatMap (·.interactionsWith ch) =
        (rs.interactions (ctx.source.resources .boundaryBytes) (ctx.target.resources .boundaryBytes)).filter (fun m => m.channel = ch) := by
  classical
  obtain ⟨r,h,p,s,e,tail,cr,ch,cp,cs,ce⟩ := suffix_tables ctx w
  obtain ⟨last,unique⟩ := one_endpoint _ _ _ e ce
  let limit := ctx.limits.boundaryBytes
  let initial := ctx.source.resources .boundaryBytes
  let final := ctx.target.resources .boundaryBytes
  let ram (env : Environment SP1Field) := (ramComponent.rowInput env,ramComponent.rowOutput env)
  let step := retirementComponent limit (p := SP1Prime)
  let fixed := endpointsComponent limit initial final (p := SP1Prime)
  let rs : SuffixRows := ⟨decoded r ram,decoded h hostComponent.rowInput,decoded p partComponent.rowInput,
    decoded s step.rowInput,fixed.rowInput (e.environment last)⟩
  have each {t : Table SP1Field} (mem : t ∈ [r,h,p,s,e]) : t.Constraints := by
    rw [← tail] at mem
    exact valid t (List.mem_of_mem_drop mem)
  refine ⟨rs,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact decoded_checked r cr (each (by simp)) ram
      (fun x => IsBool x.1.active ∧ x.1.clock.Bounded ∧ x.1.prior.isU64 ∧ x.1.next.isU64 ∧
        x.2 = x.1.receipt (WordCount.count x.1.prior.toBitVec64) (WordCount.count x.1.next.toBitVec64)) ram_checked
  · exact decoded_checked h ch (each (by simp)) _ _ host_checked
  · exact decoded_checked p cp (each (by simp)) _ _ part_checked
  · exact decoded_checked s cs (each (by simp)) _ _ (retirement_checked limit)
  · apply endpoints_checked limit initial final
    exact ce ▸ (each (t := e) (by simp) last (by simp only [unique,List.mem_singleton]))
  · intro channel
    rw [tail,flatten]
    apply congrArg
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [decoded_ledger r cr ram (fun r => [ramChannel.pulledIfValue r.1.active r.1.transfer,contributionChannel.pushedIfValue r.1.active r.2]) ram_values,
      decoded_ledger h ch hostComponent.rowInput (fun r => [headerChannel.pulledIfValue r.active r.header,contributionChannel.pushedIfValue r.active r.receipt]) host_values,
      decoded_ledger p cp partComponent.rowInput (fun r => [contributionChannel.pulledIfValue r.active r.receipt,prefixChannel.pulledIfValue r.active r.before,
        prefixChannel.pushedIfValue r.more r.next,summaryChannel.pushedIfValue r.last r.next]) part_values,
      decoded_ledger s cs step.rowInput (fun r => [summaryChannel.pulledIfValue r.active r.summary,prefixChannel.pushedIfValue r.active r.start,
        cutChannel.pulledIfValue r.active (r.previousRank,r.change.amounts.before),cutChannel.pushedIfValue r.active (r.nextRank,r.change.amounts.after)]) (retirement_values limit)]
    have lastValues := endpoints_values limit initial final (e.environment last)
    have fixedValues : e.interactions = [cutChannel.pulledValue (rs.endpoint.1,Address.ofNat final),
      cutChannel.pushedIfValue rs.endpoint.2 (Address.ofNat 0,Address.ofNat initial)] := by
      simp only [Table.interactions,unique,List.flatMap_cons,List.flatMap_nil,List.append_nil,ce]
      exact lastValues
    rw [fixedValues]
    simp only [SuffixRows.interactions,rs,List.append_assoc]
    rfl

end SP1Clean.Export.NativeShard.SpatialReads.Payload
