module

public import SP1Clean.Proofs.Completeness.WriteProbeTable
import ToClean.Air.GuardedLedger

/-! # A single physical WRITE probe table for multiple read sources

Queries about touched words and quiet words can be scheduled together. Signed per-payload
sums compose across the two groups. The actual table pads their joint demand only once.
-/

public section

open Clean

namespace SP1Clean.WriteProbe

open Circuit Air.Flat
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

private theorem version_sum (inputs : List (Inputs (ZMod p))) (data : ProverData (ZMod p)) (height) (msg : Array (ZMod p)) :
    balanceOf ((table inputs data height).interactionsWith versionChannel.toRaw) msg =
      balanceOf ((inputs.map Inputs.version).map versionChannel.pulledValue) msg := by
  rw [table_versions,← List.map_eq_flatMap,physicalInputs,WitnessGeneration.guarded_pull_sum]

private theorem read_sum (inputs : List (Inputs (ZMod p))) (data : ProverData (ZMod p)) (height) (msg : Array (ZMod p)) :
    balanceOf ((table inputs data height).interactionsWith readChannel.toRaw) msg =
      balanceOf ((inputs.map Inputs.read).map readChannel.pushedValue) msg := by
  rw [table_reads,← List.map_eq_flatMap,physicalInputs,WitnessGeneration.guarded_push_sum]

/-- On the joint physical table both raw channels occupy its scheduled height. Each
message's signed sum is exactly the sum of its contributions from both source groups. -/
theorem joint_ledgers (left right : List (Inputs (ZMod p))) (data : ProverData (ZMod p)) (hl hr hj) :
    let l := table left data hl
    let r := table right data hr
    let joint := table (left ++ right) data hj
    let width := WitnessGeneration.demandHeight (left.length + right.length)
    (joint.interactionsWith versionChannel.toRaw).length = width ∧
      (joint.interactionsWith readChannel.toRaw).length = width ∧
      ∀ msg, balanceOf (joint.interactionsWith versionChannel.toRaw) msg =
          balanceOf (l.interactionsWith versionChannel.toRaw) msg + balanceOf (r.interactionsWith versionChannel.toRaw) msg ∧
        balanceOf (joint.interactionsWith readChannel.toRaw) msg =
          balanceOf (l.interactionsWith readChannel.toRaw) msg + balanceOf (r.interactionsWith readChannel.toRaw) msg := by
  intro l r joint width
  refine ⟨?_,?_,fun msg => ?_⟩
  · dsimp only [joint,width]
    rw [table_versions,← List.map_eq_flatMap,List.length_map,physicalInputs_length,List.length_append]
  · dsimp only [joint,width]
    rw [table_reads,← List.map_eq_flatMap,List.length_map,physicalInputs_length,List.length_append]
  · simp only [joint,l,r,version_sum,read_sum,List.map_append,balanceOf_append,and_self]

end SP1Clean.WriteProbe
