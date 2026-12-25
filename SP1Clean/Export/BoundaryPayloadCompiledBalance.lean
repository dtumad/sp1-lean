module

public import SP1Clean.Export.BoundaryPayloadOriginalFunding

/-! # Complete signed balance of the generated 130-table witness

All signed checks apply to the same actual installed tables. Six new channels are
paid by the original records and the ordered tape. Each older channel retains its
original balance on the unmodified row arrays.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat BoundaryPayload

private theorem privateNames (ch : RawChannel SP1Field) (ram : ch.name ≠ "sp1.native.boundary_payload_ram")
    (host : ch.name ≠ "sp1.native.boundary_payload_host") : ch ≠ ramChannel.toRaw ∧ ch ≠ headerChannel.toRaw :=
  ⟨fun h => ram (congrArg RawChannel.name h),fun h => host (congrArg RawChannel.name h)⟩

variable (ctx : InstalledAssembly.Context)

private theorem registered : (assembly ctx).channels = channels ++ (prior ctx).channels := rfl

attribute [local irreducible] HintPeaks.assembly marked assembly

/-- Every signed LogUp ledger of the constructed native witness balances, including the original Byte and ROM tables. -/
theorem compiled_balanced (w : EnsembleWitness (prior ctx)) (old : w.Balanced .logUp)
    (gs : List RetirementGroup) (known : SourceFacts ctx w) (fit : (receiverInputs ctx w gs).Fits)
    (valid : (receiverInputs ctx w gs).Valid ctx)
    (receipts : (gs.flatMap RetirementGroup.receipts).Perm
      ((receiverInputs ctx w gs).ram.map Ram.measured ++ (receiverInputs ctx w gs).host.map Host.receipt)) :
    (extendWitness ctx w (receiverInputs ctx w gs) fit).Balanced .logUp := by
  let input := receiverInputs ctx w gs
  have sources := source_funding ctx w gs known fit valid
  have receiver := known.receivers ctx gs
  have inside := Inputs.grouped_funding ctx input valid (fun r m => (receiver.1 r m).2) (fun r m => (receiver.2 r m).2) receipts
  intro ch member
  rw [registered] at member
  rcases List.mem_append.mp member with added | existing
  · have internal (ch : RawChannel SP1Field) (m : ch ∈ channels) (one : ch ≠ ramChannel.toRaw ∧ ch ≠ headerChannel.toRaw)
        (paid : LogUpBalanced (input.encoded.ledger (ctx.source.resources .boundaryBytes) (ctx.target.resources .boundaryBytes) ch)) :
        LogUpBalanced ((extendWitness ctx w input fit).interactionsWith ch) := by
      rw [compiled_internal ctx w input fit valid ch m one]
      exact paid
    simp only [channels,List.mem_cons,List.not_mem_nil,or_false] at added
    rcases added with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sources.1
    · exact sources.2
    · exact internal _ (by simp [channels]) (privateNames _ (by decide) (by decide)) inside.1
    · exact internal _ (by simp [channels]) (privateNames _ (by decide) (by decide)) inside.2.1
    · exact internal _ (by simp [channels]) (privateNames _ (by decide) (by decide)) inside.2.2.1
    · exact internal _ (by simp [channels]) (privateNames _ (by decide) (by decide)) inside.2.2.2
  · rw [compiled_original ctx w input fit ch existing]
    exact old ch existing

/-- The actual data-only payload compiler returns the installed witness and all its native local and signed checks. -/
theorem compilePayload?_funded (w : EnsembleWitness (prior ctx)) (checked : w.Constraints) (old : w.Balanced .logUp)
    (gs : List RetirementGroup) (known : SourceFacts ctx w) (fit : (receiverInputs ctx w gs).Fits)
    (valid : (receiverInputs ctx w gs).Valid ctx)
    (receipts : (gs.flatMap RetirementGroup.receipts).Perm
      ((receiverInputs ctx w gs).ram.map Ram.measured ++ (receiverInputs ctx w gs).host.map Host.receipt)) :
    ∃ out, compilePayload? ctx w gs = some out ∧ out.publicInput = w.publicInput ∧ out.Constraints ∧ out.Balanced .logUp := by
  refine ⟨extendWitness ctx w (receiverInputs ctx w gs) fit,?_,?_,compiled_constraints ctx w checked _ fit valid,
    compiled_balanced ctx w old gs known fit valid receipts⟩
  · simp only [compilePayload?,dite_eq_left fit]
  · exact ((appended ctx).extend_publicInput ..).trans ((preserved ctx).symm.publicInput w)

end SP1Clean.Export.NativeShard.SpatialReads.Payload
