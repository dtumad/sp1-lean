module

public import SP1Clean.Export.BoundaryPayloadReceiverCapacity
public import SP1Clean.Export.BoundaryPayloadOriginalFunding
import SP1Clean.Proofs.Completeness.BoundaryPayloadCapacity
import SP1Clean.Export.BoundaryPayloadPublisherLedgers
import ToClean.Air.RelabelInverse

/-! # Field capacity of every channel on the constructed 130-table witness

The two published channels include every disabled prefix site. The four private
channels use the independently padded RAM, host, grouping and retirement tables.
All 64 earlier channel sizes are preserved on the installed witness.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat WitnessGeneration Semantics Machine TraceGen FormalModel.Shard BoundaryPayload

private theorem registered (ctx : InstalledAssembly.Context) : (assembly ctx).channels = channels ++ (prior ctx).channels := rfl

attribute [local irreducible] HintPeaks.assembly marked assembly

private theorem double_rows {A B : Type*} (xs : List A) (f g : A → B) :
    (xs.flatMap (fun a => [f a,g a])).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]; omega

private theorem fits_field {xs : List (Interaction SP1Field)} (small : xs.length < SP1Prime) :
    (Balance.logUp (F := SP1Field)).fits xs.length := by
  simpa only [Balance.logUp,decide_eq_true_eq,ComputableRingChar.char_eq,ZMod.ringChar_zmod_n] using small

private theorem fit_all (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) (oldFit : w.InteractionsFit .logUp)
    (input : Inputs) (fit : input.Fits) (valid : input.Valid ctx)
    (ram : ordinaryRamSites ctx w + hintRamSites ctx w + input.encoded.ram.length < SP1Prime)
    (host : (hostOccurrences ctx w .hintRead).length + (hostOccurrences ctx w .write).length + input.encoded.host.length < SP1Prime)
    (contribution : input.encoded.ram.length + input.encoded.host.length + input.encoded.parts.length < SP1Prime)
    (prefixBound : 2 * input.encoded.parts.length + input.encoded.retirements.length < SP1Prime)
    (summary : input.encoded.parts.length + input.encoded.retirements.length < SP1Prime)
    (cut : 2 * input.encoded.retirements.length + 2 < SP1Prime) :
    (extendWitness ctx w input fit).InteractionsFit .logUp := by
  intro ch member
  rw [registered] at member
  rcases List.mem_append.mp member with fresh | prior
  · apply fits_field
    have privateEq (channel : RawChannel SP1Field) (new : channel ∈ channels)
        (r : channel.name ≠ (ramChannel (p := SP1Prime)).toRaw.name) (h : channel.name ≠ (headerChannel (p := SP1Prime)).toRaw.name) :=
      compiled_internal ctx w input fit valid channel new ⟨ne_of_apply_ne RawChannel.name r,ne_of_apply_ne RawChannel.name h⟩
    have present := fresh
    simp only [channels,List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [extendWitness,(appended ctx).extend_ledger,ram_published,(preserved ctx).transport_symm,
        added_ledger ctx _ _ _ valid,SuffixRows.ram_ledger]
      simpa only [List.length_append,List.length_map,ram_site_count] using ram
    · rw [extendWitness,(appended ctx).extend_ledger,host_published,(preserved ctx).transport_symm,
        added_ledger ctx _ _ _ valid,SuffixRows.host_ledger]
      simpa only [List.length_append,List.length_map,host_site_count] using host
    · rw [privateEq contributionChannel.toRaw present (by decide) (by decide),SuffixRows.contribution_ledger]
      simpa only [List.length_append,List.length_map] using contribution
    · rw [privateEq prefixChannel.toRaw present (by decide) (by decide),SuffixRows.prefix_ledger]
      simpa only [List.length_append,List.length_map,double_rows] using prefixBound
    · rw [privateEq summaryChannel.toRaw present (by decide) (by decide),SuffixRows.summary_ledger]
      simpa only [List.length_append,List.length_map] using summary
    · rw [privateEq cutChannel.toRaw present (by decide) (by decide),SuffixRows.cut_ledger]
      simpa only [List.length_append,List.length_cons,List.length_nil,double_rows] using cut
  · rw [compiled_original ctx w input fit ch prior]
    exact oldFit ch prior

/-- The actual extended native witness fits LogUp on every registered channel at its
own generated heights. The group permutation is needed only through its length. -/
theorem compiled_field_fit {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {w : EnsembleWitness (prior ctx)}
    (made : SparseTape.compileHintPeaks? ctx events = some w) (oldFit : w.InteractionsFit .logUp)
    (gs : List RetirementGroup) (total : (gs.flatMap RetirementGroup.receipts).length = (ramRecords ctx w).length + (hostRecords ctx w).length)
    (fit : (receiverInputs ctx w gs).Fits) (valid : (receiverInputs ctx w gs).Valid ctx) :
    (extendWitness ctx w (receiverInputs ctx w gs) fit).InteractionsFit .logUp := by
  let rs := ramRecords ctx w
  let hs := hostRecords ctx w
  have live : ∀ g ∈ gs, g.receipts ≠ [] := tape_groups_nonempty valid.tape
  have count : gs.length ≤ rs.length + hs.length := (groups_le_receipts gs live).trans_eq total
  have parts : (gs.flatMap RetirementGroup.parts).length = rs.length + hs.length := (parts_length gs).trans total
  obtain ⟨ordinary,words⟩ := compiled_ram_sites execution preset made
  obtain ⟨_,_,read,write⟩ := compiled_host_sites execution preset made
  obtain ⟨activeRam,activeHost⟩ := original_site_bounds ctx w
  have eventsFit : events.length ≤ 2^21 := execution.1.1.work.1.trans preset.1
  have paid : 4 * hintRamSites ctx w ≤ ctx.limits.writeBytes := words.trans (execution.1.1.2.2.1 .writeBytes)
  have bytesFit : ctx.limits.writeBytes ≤ 2^24 := preset.2.2.2.1
  obtain ⟨ram,host,contribution,prefixBound,summary,cut⟩ := ledger_capacity events.length ctx.limits.writeBytes
    (ordinaryRamSites ctx w) (hintRamSites ctx w) (hostOccurrences ctx w .hintRead).length (hostOccurrences ctx w .write).length
    rs.length hs.length gs.length eventsFit bytesFit ordinary paid read write activeRam activeHost count
  let input := receiverInputs ctx w gs
  have r : input.encoded.ram.length = demandHeight rs.length := by
    simp only [input,Inputs.encoded,receiverInputs,List.length_map,demandRows_length,rs]
  have h : input.encoded.host.length = demandHeight hs.length := by
    simp only [input,Inputs.encoded,receiverInputs,demandRows_length,List.length_map,hs]
  have p : input.encoded.parts.length = demandHeight (rs.length + hs.length) := by
    simp only [input,Inputs.encoded,Inputs.parts,receiverInputs,demandRows_length,parts]
  have t : input.encoded.retirements.length = demandHeight gs.length := by
    simp only [input,Inputs.encoded,receiverInputs,demandRows_length,compileRetirements_length]
  apply fit_all ctx w oldFit input fit valid
  · rwa [r]
  · rwa [h]
  · rwa [r,h,p]
  · rwa [p,t]
  · rwa [p,t]
  · rwa [t]

end SP1Clean.Export.NativeShard.SpatialReads.Payload
