module

public import SP1Clean.Proofs.Completeness.WriteProbeTable
public import SP1Clean.Proofs.Completeness.WriteProbeInputs

/-! # Building WRITE probe rows from installed per-key Memory versions -/

public section

open Clean

namespace SP1Clean.WriteProbe
open Circuit Air.Flat

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Batch lookup retains the caller's order and repeated requests. Each request carries a
physical execution cut and the concrete source location to inspect at that cut. -/
@[expose] def inputsAt? (snapshot : Semantics.MemorySnapshot) (rows : List (Semantics.RowFacts p)) (clock : ℕ → ℕ)
    (requests : List (ℕ × Semantics.MemLoc)) : Option (List (Inputs (ZMod p))) :=
  requests.mapM fun (cut, loc) => inputAt? snapshot rows loc (clock cut)

private theorem collect {α β : Type} (f : α → Option β) (rel : α → β → Prop) (honest : β → Prop)
    (requests : List α) (available : ∀ a ∈ requests, ∃ b, f a = some b ∧ honest b ∧ rel a b) :
    ∃ inputs, requests.mapM f = some inputs ∧ List.Forall₂ rel requests inputs ∧ ∀ b ∈ inputs, honest b := by
  induction requests with
  | nil => exact ⟨[], rfl, .nil, by simp⟩
  | cons a rest ih =>
    obtain ⟨b, head, good, response⟩ := available a List.mem_cons_self
    obtain ⟨tail, found, paired, valid⟩ := ih (fun a m => available a (List.mem_cons_of_mem _ m))
    refine ⟨b :: tail, by simp [List.mapM_cons, head, found], .cons response paired, ?_⟩
    intro x member
    rcases List.mem_cons.mp member with rfl | occurs
    · exact good
    · exact valid x occurs

open Semantics Soundness

/-- Construct a demand-padded physical table for any finite list of legal read-only probes on
a checked installed prefix. Every receipt matches its actual replay cut. The only size bound
is the physical table index; shard packet accounting gives the stronger `2^28` bound. -/
theorem installed_table {q : ℕ} [Fact q.Prime] [Fact (2 ^ 25 < q)] [Fact (2 ^ 17 < q)]
    {extra : List (Component (ZMod q))} [GroundingResources extra]
    {image : ProgramImage} {source : ExecutionSnapshot} {final : HostHintQueue.State (ZMod q)}
    {bankFinal : HostState} {channels : List (RawChannel (ZMod q))}
    [HostFinalMemory.Registration image source extra HostCallReceivers.available
      (HostHintReadLocal.sourceResources source.host.io.hints) channels]
    {names : HostFinalMemory.UniqueNames image source extra HostCallReceivers.available
      (HostHintReadLocal.sourceResources source.host.io.hints)}
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels names)
    (checked : witness.Constraints) (balanced : HostHintQueueBoundary.Balanced witness) (data : ProverData (ZMod q)) :
    ∃ (valid : image.Valid) (carrier : HostHintReadCPU.GroundingCarrier witness),
      ∀ (requests : List (ℕ × MemLoc)), (∀ r ∈ requests, r.1 ≤ carrier.ordered.length ∧
        ValidKey r.2.busAddress ∧ carrier.timeline.start r.1 < 2 ^ 48) →
        WitnessGeneration.demandHeight requests.length ≤ UInt64.size →
        ∃ inputs height, inputsAt? source.sail.memorySnapshot (TraceGen.WriteObservations.physicalRows carrier)
            carrier.timeline.start requests = some inputs ∧
          List.Forall₂ (fun (r : ℕ × MemLoc) (i : Inputs (ZMod q)) =>
            i.read.key = Address.ofNat r.2.busAddress ∧ i.read.clock = Address.ofNat (carrier.timeline.start r.1) ∧
            ∃ s, carrier.pairedTrajectory valid r.1 = some s ∧ locContent s.sail r.2 = some i.read.value.toBitVec64)
            requests inputs ∧ (table inputs data height).Constraints ∧ (table inputs data height).Guarantees := by
  obtain ⟨valid, carrier, each⟩ := installed_inputs witness checked balanced
  refine ⟨valid, carrier, fun requests domain fits => ?_⟩
  let f := fun (r : ℕ × MemLoc) => inputAt? source.sail.memorySnapshot (TraceGen.WriteObservations.physicalRows carrier)
    r.2 (carrier.timeline.start r.1)
  let rel := fun (r : ℕ × MemLoc) (i : Inputs (ZMod q)) =>
    i.read.key = Address.ofNat r.2.busAddress ∧ i.read.clock = Address.ofNat (carrier.timeline.start r.1) ∧
    ∃ s, carrier.pairedTrajectory valid r.1 = some s ∧ locContent s.sail r.2 = some i.read.value.toBitVec64
  have available r (member : r ∈ requests) : ∃ input, f r = some input ∧ ProverAssumptions input ∧ rel r input := by
    obtain ⟨cut, key, clock⟩ := domain r member
    obtain ⟨s, reached, one⟩ := each r.1 cut
    obtain ⟨input, found, honest, address, time, value⟩ := one r.2 key clock
    exact ⟨input, found, honest, address, time, s, reached, value⟩
  obtain ⟨inputs, found, paired, honest⟩ := collect f rel ProverAssumptions requests available
  have height : WitnessGeneration.demandHeight inputs.length ≤ UInt64.size := paired.length_eq ▸ fits
  exact ⟨inputs, height, found, paired, table_complete honest data height⟩

end SP1Clean.WriteProbe
