module

public import SP1Clean.Export.BoundaryPayloadGroupedFunding
import SP1Clean.Export.BoundaryPayloadPublisherLedgers
import ToClean.Air.RelabelInverse
import ToClean.Air.AppendedAuthentication
import ToClean.Air.GatedFunding

/-! # Funding original payload records and every older native channel

A receiver is generated from each selected original row, including duplicate
messages. The full physical publication ledger still contains all disabled rows.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat WitnessGeneration BoundaryPayload Semantics
attribute [local instance 2000] FiniteField.instDecidableEq
variable (ctx : InstalledAssembly.Context)
attribute [local irreducible] HintPeaks.assembly marked assembly

/-- Encoding and activity facts read from the thirteen original publisher components. -/
structure SourceFacts (w : EnsembleWitness (prior ctx)) : Prop where
  ramBits : ∀ f x, x ∈ ramOccurrences ctx w f → IsBool x.1
  hostBits : ∀ f x, x ∈ hostOccurrences ctx w f → IsBool x.1
  ram : ∀ m ∈ ramRecords ctx w, m.clk_high.val < 2^24 ∧ m.clk_low.val < 2^24 ∧ m.previous.isU64 ∧ m.current.isU64
  host : ∀ h ∈ hostRecords ctx w, h.Encoded ∧ (h.hint = 0 → ∃ fd, h.route = ((WriteRoute.ofDescriptor fd).tag : SP1Field))

/-- The raw receiver inputs have the validity and activity used by the native compilers. -/
theorem SourceFacts.receivers {w : EnsembleWitness (prior ctx)} (known : SourceFacts ctx w) (gs : List RetirementGroup) :
    let input := receiverInputs ctx w gs
    (∀ r ∈ input.ram, (IsBool r.active ∧ r.clock.Bounded ∧ r.prior.isU64 ∧ r.next.isU64) ∧ r.active = 1) ∧
    (∀ r ∈ input.host, r.Valid ∧ r.active = 1) := by
  constructor
  · intro r member
    obtain ⟨m,old,rfl⟩ := List.mem_map.mp member
    obtain ⟨hi,lo,p,n⟩ := known.ram m old
    exact ⟨⟨Or.inr rfl,(Ram.encode_transfer m hi lo).2.1,p,n⟩,rfl⟩
  · intro r member
    obtain ⟨h,old,rfl⟩ := List.mem_map.mp member
    obtain ⟨enc,tag⟩ := known.host h old
    exact ⟨Host.fromHeader_valid _ enc tag,(Host.fromHeader_source _ enc).2⟩

/-- Every original signed ledger is unchanged on the constructed 130-table witness. -/
theorem compiled_original (w : EnsembleWitness (prior ctx)) (input : Inputs) (fit : input.Fits) (ch : RawChannel SP1Field)
    (old : ch ∈ (prior ctx).channels) : (extendWitness ctx w input fit).interactionsWith ch = w.interactionsWith ch := by
  have separate := old_separate ctx ch old
  have keep : ch ≠ ramChannel.toRaw ∧ ch ≠ headerChannel.toRaw :=
    ⟨fun e => separate (e ▸ List.mem_cons_self),fun e => separate (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)⟩
  rw [extendWitness,(appended ctx).extend_ledger,(preserved ctx).symm.ledger _ ch keep]
  suffices none : (addedTables ctx w.data input fit).flatMap (·.interactionsWith ch) = [] by rw [none,List.append_nil]
  apply List.flatMap_eq_nil_iff.mpr
  intro t mem
  apply t.interactionsWith_nil_of_channel_not_mem
  have entry := List.mem_map_of_mem (f := Table.component) mem
  rw [added_components] at entry
  exact fun used => separate (extra_registered ctx entry used)

/-- The four non-source payload channels contain only the five tables' concrete decoded rows. -/
theorem compiled_internal (w : EnsembleWitness (prior ctx)) (input : Inputs) (fit : input.Fits) (valid : input.Valid ctx)
    (ch : RawChannel SP1Field) (fresh : ch ∈ channels) (private_ : ch ≠ ramChannel.toRaw ∧ ch ≠ headerChannel.toRaw) :
    (extendWitness ctx w input fit).interactionsWith ch =
      input.encoded.ledger (ctx.source.resources .boundaryBytes) (ctx.target.resources .boundaryBytes) ch := by
  rw [extendWitness,(appended ctx).extend_ledger,(preserved ctx).symm.ledger _ ch private_,
    w.interactionsWith_nil_of_not_registered ch (fun old => old_separate ctx ch old fresh),List.nil_append,added_ledger ctx _ _ fit valid]

/-- Both original source ledgers are funded by the corresponding receiver generated from each active original record. -/
theorem source_funding (w : EnsembleWitness (prior ctx)) (gs : List RetirementGroup) (known : SourceFacts ctx w)
    (fit : (receiverInputs ctx w gs).Fits) (valid : (receiverInputs ctx w gs).Valid ctx) :
    let full := extendWitness ctx w (receiverInputs ctx w gs) fit
    LogUpBalanced (full.interactionsWith ramChannel.toRaw) ∧ LogUpBalanced (full.interactionsWith headerChannel.toRaw) := by
  let input := receiverInputs ctx w gs
  have ok := known.receivers ctx gs
  let ramSrc := ramFamilies.flatMap (ramOccurrences ctx w)
  let hostSrc := hostFamilies.flatMap (hostOccurrences ctx w)
  have ramEq : (live ramSrc Prod.fst).map Prod.snd = ramRecords ctx w := by
    apply congrArg (List.map Prod.snd)
    exact List.filter_congr fun r _ => Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq])
  have hostEq : (live hostSrc Prod.fst).map Prod.snd = hostRecords ctx w := by
    apply congrArg (List.map Prod.snd)
    exact List.filter_congr fun r _ => Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq])
  constructor
  · rw [extendWitness,(appended ctx).extend_ledger,ram_published,(preserved ctx).transport_symm,added_ledger ctx _ _ _ valid,
      SuffixRows.ram_ledger]
    simp only [Inputs.encoded,List.map_map,Function.comp_def]
    apply ramChannel.gated_logUp_of_perm ramSrc Prod.fst Prod.snd (demandRows input.ram Ram.padding) Ram.active Ram.transfer
    · intro x m
      obtain ⟨f,_,mem⟩ := List.mem_flatMap.mp m
      exact known.ramBits f x mem
    · exact demandRows_all input.ram Ram.padding (fun r => IsBool r.active) (fun r m => (ok.1 r m).1.1) Ram.padding_valid.1
    · change ((live ramSrc Prod.fst).map Prod.snd).Perm ((live (demandRows input.ram Ram.padding) Ram.active).map _)
      rw [ramEq,padded_active input.ram Ram.padding Ram.active Ram.padding_inactive (fun r m => (ok.1 r m).2)]
      apply List.Perm.of_eq
      change ramRecords ctx w = ((ramRecords ctx w).map Ram.encode).map Ram.transfer
      rw [List.map_map]
      apply Eq.trans (List.map_id (ramRecords ctx w)).symm
      exact List.map_congr_left (fun m mem => ((Ram.encode_transfer m (known.ram m mem).1 (known.ram m mem).2.1).1).symm)
  · rw [extendWitness,(appended ctx).extend_ledger,host_published,(preserved ctx).transport_symm,added_ledger ctx _ _ _ valid,
      SuffixRows.host_ledger]
    apply headerChannel.gated_logUp_of_perm hostSrc Prod.fst Prod.snd (demandRows input.host Host.padding) Host.active Host.header
    · intro x m
      obtain ⟨f,_,mem⟩ := List.mem_flatMap.mp m
      exact known.hostBits f x mem
    · exact demandRows_all input.host Host.padding (fun r => IsBool r.active) (fun r m => (ok.2 r m).1.1) Host.padding_valid.1
    · change ((live hostSrc Prod.fst).map Prod.snd).Perm ((live (demandRows input.host Host.padding) Host.active).map _)
      rw [hostEq,padded_active input.host Host.padding Host.active Host.padding_inactive (fun r m => (ok.2 r m).2)]
      apply List.Perm.of_eq
      change hostRecords ctx w = ((hostRecords ctx w).map Host.fromHeader).map Host.header
      rw [List.map_map]
      apply Eq.trans (List.map_id (hostRecords ctx w)).symm
      exact List.map_congr_left (fun h mem => ((Host.fromHeader_source h (known.host h mem).1).1).symm)

end SP1Clean.Export.NativeShard.SpatialReads.Payload
