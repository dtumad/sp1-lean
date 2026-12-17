module

public import SP1Clean.Native.Operations.BoundaryPayloadEndpoints
public import SP1Clean.Native.Operations.BoundaryPayloadHost
public import SP1Clean.Native.Operations.BoundaryPayloadRam
public import SP1Clean.Math.SP1Field
import ToClean.Air.ChannelClosure

/-! # Decoding local constraints of the five installed payload receivers

These row contracts apply to arbitrary physical environments. Each local guarantee
is universally true on its explicitly registered structural channel. Authenticity
and chronology follow from the signed ensemble ledgers.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit Air.Flat

private def localChannels : List (RawChannel SP1Field) :=
  [ramChannel.toRaw,headerChannel.toRaw,contributionChannel.toRaw,prefixChannel.toRaw,summaryChannel.toRaw,cutChannel.toRaw]

private theorem local_guarantees (ch : RawChannel SP1Field) (listed : ch ∈ localChannels) :
    ∀ mult msg data, ch.Guarantees mult msg data := by
  simp only [localChannels,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [Channel.toRaw,ramChannel,headerChannel,contributionChannel,prefixChannel,summaryChannel,cutChannel]

private theorem checked {comp : Component SP1Field} (env : Environment SP1Field) (listed : comp.circuit.channelsWithGuarantees ⊆ localChannels)
    (assumed : comp.CircuitAssumptions env) (valid : comp.operations.ConstraintsHold env) : comp.Spec env := by
  apply (Component.weakSoundness assumed valid ?_).1
  apply (Operations.guarantees_iff _ _ _ (comp.inChannelsOrGuarantees env)).mpr
  exact fun ch mem => Operations.channelGuarantees_of_trivial _ (local_guarantees ch (listed mem)) _ _

/-- Original words and the active flag determine the exact physical receiver output. -/
theorem ram_checked (env : Environment SP1Field) (valid : ramComponent.operations.ConstraintsHold env) :
    let r := ramComponent.rowInput env
    IsBool r.active ∧ r.clock.Bounded ∧ r.prior.isU64 ∧ r.next.isU64 ∧
      ramComponent.rowOutput env = r.receipt (WordCount.count r.prior.toBitVec64) (WordCount.count r.next.toBitVec64) := by
  apply checked (comp := ramComponent) env _ trivial valid
  change [(ramChannel (p := SP1Prime)).toRaw] ⊆ localChannels
  simp [localChannels]

/-- The unpadded length and both signed outputs on each checked host row. -/
theorem host_checked (env : Environment SP1Field) (valid : hostComponent.operations.ConstraintsHold env) :
    (hostComponent.rowInput env).Valid := by
  apply checked (comp := hostComponent) env _ trivial valid
  change [(headerChannel (p := SP1Prime)).toRaw] ⊆ localChannels
  simp [localChannels]

/-- The activity, original clock and checked natural additions at one prefix step. -/
theorem part_checked (env : Environment SP1Field) (valid : partComponent.operations.ConstraintsHold env) :
    (partComponent.rowInput env).Valid := by
  apply checked (comp := partComponent) env _ trivial valid
  change [(contributionChannel (p := SP1Prime)).toRaw,prefixChannel.toRaw] ⊆ localChannels
  simp [localChannels]

/-- Raw local constraints force the completed event's cut bound and chronological rank. -/
theorem retirement_checked (limit : ℕ) (env : Environment SP1Field) (valid : (retirementComponent limit).operations.ConstraintsHold env) :
    ((retirementComponent limit).rowInput env).Valid limit := by
  apply checked (comp := retirementComponent limit) env _ trivial valid
  change [(summaryChannel (p := SP1Prime)).toRaw,cutChannel.toRaw] ⊆ localChannels
  simp [localChannels]

/-- The singleton is tied to the natural measurements of both semantic boundaries. -/
theorem endpoints_checked (limit initial final : ℕ) (env : Environment SP1Field)
    (valid : (endpointsComponent limit initial final).operations.ConstraintsHold env) :
    let r := (endpointsComponent limit initial final).rowInput env
    EndpointsFit limit initial final ∧ r.2 = 1 ∧ Address.Bounded r.1 := by
  apply checked (comp := endpointsComponent limit initial final) env _ trivial valid
  change [(cutChannel (p := SP1Prime)).toRaw] ⊆ localChannels
  simp [localChannels]

end SP1Clean.BoundaryPayload
