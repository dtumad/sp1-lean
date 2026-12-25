module

public import SP1Clean.Export.BoundaryPayloadCompiler
public import SP1Clean.Export.BoundaryPayloadSuffixLedgers
import ToClean.Air.TableReadback
import SP1Clean.Proofs.Operations.BoundaryPayloadCutValues
import SP1Clean.Proofs.Operations.BoundaryPayloadRowChecks
import SP1Clean.Proofs.Operations.BoundaryPayloadSourceValues

/-! # Recovering the actual generated signed rows and their complete occurrence list

The RAM receipt is the locally checked population output. Every other interaction
is read from the native input cells, including all padding and the fixed terminal
gate. The same installed witness retains the original local constraints.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat WitnessGeneration BoundaryPayload
variable (ctx : InstalledAssembly.Context)

/-- Semantic conditions used to build the five checked native components, prior to channel funding. -/
structure Inputs.Valid (input : Inputs) : Prop where
  ram : ∀ r ∈ input.ram, IsBool r.active ∧ r.clock.Bounded ∧ r.prior.isU64 ∧ r.next.isU64
  host : ∀ r ∈ input.host, r.Valid
  tape : TapeValid ctx.limits.boundaryBytes 0 (ctx.source.resources .boundaryBytes) (ctx.target.resources .boundaryBytes) input.groups
  endpoints : EndpointsFit ctx.limits.boundaryBytes (ctx.source.resources .boundaryBytes) (ctx.target.resources .boundaryBytes)

private theorem all_parts (gs : List RetirementGroup) (l rank initial final : ℕ) (tape : TapeValid l rank initial final gs) :
    ∀ p ∈ gs.flatMap RetirementGroup.parts, p.Valid := by
  induction gs generalizing rank initial with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨good,_,_,next⟩ := tape
    intro p mem
    exact (List.mem_append.mp mem).elim (g.parts_valid good p) (ih _ _ next p)

/-- The generated local witness satisfies every original and appended component after final-data installation. -/
theorem compiled_constraints (w : EnsembleWitness (prior ctx)) (checked : w.Constraints) (input : Inputs)
    (fit : input.Fits) (valid : input.Valid ctx) : (extendWitness ctx w input fit).Constraints := by
  apply (appended ctx).extend_constraints _ _ _ (lookupFree ctx) ((preserved ctx).symm.constraints w checked)
  intro t mem
  simp only [addedTables,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact ramTable_checked _ _ _ valid.ram
  · exact hostTable_checked _ _ _ valid.host
  · exact partTable_checked _ _ _ (all_parts _ _ 0 _ _ valid.tape)
  · exact retirementTable_checked _ _ _ _ fun r m => (compileRetirements_valid _ _ _ _ _ valid.tape r m).1
  · exact endpointTable_checked _ _ _ _ _ valid.endpoints

/-- The complete physical receipt arrays in installed order retain all padded inputs. -/
@[expose] def Inputs.encoded (input : Inputs) : SuffixRows :=
  ⟨(demandRows input.ram Ram.padding).map (fun r => (r,r.measured)),demandRows input.host Host.padding,
    demandRows input.parts BoundaryPayload.Part.padding,demandRows (compileRetirements 0 input.groups) Retirement.padding,
    (Address.ofNat (finalRank 0 input.groups),1)⟩

private theorem ram_interactions (rows : List (Ram SP1Field)) (data : ProverData SP1Field) (fit)
    (ok : ∀ r ∈ rows, IsBool r.active ∧ r.clock.Bounded ∧ r.prior.isU64 ∧ r.next.isU64) :
    (ramTable rows data fit).interactions = (demandRows rows Ram.padding).flatMap (fun r =>
      [ramChannel.pulledIfValue r.active r.transfer,contributionChannel.pushedIfValue r.active r.measured]) := by
  apply Table.interactions_of_readback _ ramComponent (ramTable_component ..) _ _ (ramTable_inputs _ _ _ _) (ramTable_checked _ _ _ ok)
  intro env checked
  have out := (ram_checked env checked).2.2.2.2
  simpa only [Ram.measured,out] using ram_values env

/-- Each channel projection of the generated physical tables has exactly the emitted row order and occurrences. -/
theorem added_ledger (data : ProverData SP1Field) (input : Inputs) (fit : input.Fits) (valid : input.Valid ctx) (ch : RawChannel SP1Field) :
    (addedTables ctx data input fit).flatMap (·.interactionsWith ch) =
    input.encoded.ledger (ctx.source.resources .boundaryBytes) (ctx.target.resources .boundaryBytes) ch := by
  classical
  let l := ctx.limits.boundaryBytes
  let i := ctx.source.resources .boundaryBytes
  let f := ctx.target.resources .boundaryBytes
  let ss := compileRetirements 0 input.groups
  let rr := finalRank 0 input.groups
  have h := Table.interactions_of_readback (hostTable input.host data fit.2.1) hostComponent (hostTable_component ..) _
    (fun r => [headerChannel.pulledIfValue r.active r.header,contributionChannel.pushedIfValue r.active r.receipt])
    (hostTable_inputs _ _ _ _) (hostTable_checked _ _ _ valid.host) (fun env _ => host_values env)
  have p := Table.interactions_of_readback (partTable input.parts data fit.2.2.1) partComponent (partTable_component ..) _
    (fun r => [contributionChannel.pulledIfValue r.active r.receipt,prefixChannel.pulledIfValue r.active r.before,
      prefixChannel.pushedIfValue r.more r.next,summaryChannel.pushedIfValue r.last r.next])
    (partTable_inputs _ _ _ _) (partTable_checked _ _ _ (all_parts _ _ 0 _ _ valid.tape)) (fun env _ => part_values env)
  have s := Table.interactions_of_readback (retirementTable l ss data fit.2.2.2) (retirementComponent l) (retirementTable_component ..) _
    (fun r => [summaryChannel.pulledIfValue r.active r.summary,prefixChannel.pushedIfValue r.active r.start,
      cutChannel.pulledIfValue r.active (r.previousRank,r.change.amounts.before),cutChannel.pushedIfValue r.active (r.nextRank,r.change.amounts.after)])
    (retirementTable_inputs _ _ _ _ _) (retirementTable_checked _ _ _ _ (fun r m => (compileRetirements_valid _ _ _ _ _ valid.tape r m).1))
    (fun env _ => retirement_values l env)
  have e := Table.interactions_of_readback (endpointTable l i f rr data) (endpointsComponent l i f) rfl _
    (fun r => [cutChannel.pulledValue (r.1,Address.ofNat f),cutChannel.pushedIfValue r.2 (Address.ofNat 0,Address.ofNat i)])
    (endpointTable_inputs _ _ _ _ _ _) (endpointTable_checked _ _ _ _ _ valid.endpoints) (fun env _ => endpoints_values l i f env)
  have flatten (ts : List (Table SP1Field)) : ts.flatMap (·.interactionsWith ch) = (ts.flatMap Table.interactions).filter (fun m => m.channel = ch) := by
    rw [List.filter_flatMap]
    exact List.flatMap_congr fun t _ => t.interactionsWith_eq_filter
  rw [flatten]
  apply congrArg
  simp only [addedTables,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [ram_interactions _ _ _ valid.ram,h,p,s,e]
  simp only [Inputs.encoded,SuffixRows.interactions,List.flatMap_map,List.append_assoc]
  rfl

end SP1Clean.Export.NativeShard.SpatialReads.Payload
