module

public import SP1Clean.Native.Operations.HintOccupancyStep
public import ToClean.Air.HintIndex
import ToClean.Circuit.EmptyChannelInterface
import ToClean.Gadgets.LookupProjection

/-! # Guarded suffix-occupancy rows and their physical occurrence inventory

A matched allocation ticket selects the row at its fresh pointer. The activity bit
also guards its parent lookup and the whole fanout at its child. Padding remains a
physical site on both channels, even for a zero live-count ceiling.
-/

public section

open Clean

namespace SP1Clean.HintNodeOccupancy
open Circuit Air.Flat Semantics Semantics.HintQueue

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] (limits : ResourceLimits)

/-- Each fresh row has one ticket, one parent lookup and one counted publication. -/
theorem step_ledger (r : Var Step (ZMod p)) (n : ℕ) :
    ((stepMain limits r).operations n).interactions =
      [(nodeTicket.pulled r.node).toRaw,(channel.pulled r.parent).toRaw,(channel.emitted r.readers r.child).toRaw] := by
  have quiet (s : Var Inputs (ZMod p)) (off : ℕ) :
      FlatOperation.interactions ((circuit limits).toSubcircuit off s).ops.toFlat = [] := by
    rw [FormalAssertion.toSubcircuit_interactions]
    exact interactions _ _ _
  have word (w : Var Word (ZMod p)) (off : ℕ) :
      FlatOperation.interactions (WordRangeCheck.circuit.toSubcircuit off w).ops.toFlat = [] := by
    rw [FormalAssertion.toSubcircuit_interactions]
    exact WordRangeCheck.circuit.base.interactions_eq_nil_of_channels_eq_nil rfl w off
  simp only [stepMain,circuit_norm,quiet,word,List.nil_append]
private theorem guarantees :
    (stepCircuit (p := p) limits).channelsWithGuarantees = [nodeTicket.toRaw,channel.toRaw] := rfl

private theorem range_lookups (w : Var Word (ZMod p)) (m : ℕ) :
    ((WordRangeCheck.main w).operations m).lookups = [] := by
  simp [WordRangeCheck.main,Gadgets.ToBits.rangeCheck,Gadgets.toBits,circuit_norm]

private theorem sum_lookups (x : Var AddressSum.Inputs (ZMod p)) (m : ℕ) :
    ((AddressSum.main x).operations m).lookups = [] := by
  simp [AddressSum.main,WordRangeCheck.circuit,range_lookups,Gadgets.Equality.main,circuit_norm,Operations.lookups]

private theorem ceiling_lookups (limit : ℕ) (x : Var (fields 3) (ZMod p)) (m : ℕ) :
    ((CumulativeBudget.main limit x).operations m).lookups = [] := by
  simp [CumulativeBudget.main,WordRangeCheck.circuit,range_lookups,AddressOrder.circuit,Gadgets.IsZeroField.circuit,Gadgets.Equality.main,Gadgets.ToBits.rangeCheck,Gadgets.toBits,Operations.lookups,circuit_norm]

private theorem update_lookups (x : Var Inputs (ZMod p)) (m : ℕ) :
    ((main limits x).operations m).lookups = [] := by
  simp [main,AddressSuccessor.circuit,AddressSuccessor.lookups,CumulativeBudget.circuit,ceiling_lookups,
    AddressSum.circuit,sum_lookups,AddressOrder.circuit,Gadgets.IsZeroField.circuit,Gadgets.ToBits.rangeCheck,Gadgets.toBits,
    Gadgets.Equality.circuit,Gadgets.Equality.main,circuit_norm,Operations.lookups]

private theorem step_lookups (r : Var Step (ZMod p)) (m : ℕ) :
    ((stepMain limits r).operations m).lookups = [] := by
  simp [stepMain,WordRangeCheck.circuit,range_lookups,circuit,update_lookups,circuit_norm,Operations.lookups]

instance stepSupported : Guarded.Supported (stepCircuit (p := p) limits) :=
  Guarded.Supported.of_emitted_requirements _ (step_lookups limits)
    (by intro ch member
        have known : ch = nodeTicket.toRaw ∨ ch = channel.toRaw := by
          rw [GeneralFormalCircuit.channels,guarantees] at member
          change ch ∈ [nodeTicket.toRaw,channel.toRaw] ++ [nodeTicket.toRaw,channel.toRaw] at member
          simpa [or_assoc,or_comm,or_left_comm] using member
        rcases known with rfl|rfl <;> infer_instance)
    (by intro r m ch member absent
        exact False.elim (absent (by rw [guarantees]; exact member)))

/-- A ticket demands its actual allocated node, keyed by the original pointer cells. -/
@[expose] def stepComponent : Component (ZMod p) where
  circuit := Guarded.circuit (stepCircuit limits) inferInstance
  generation := Witgen.HintIndex.unitDemandKeys (stepCircuit (p := p) limits).name nodeTicket .push
    (fun m => [m.pointer[0].val,m.pointer[1].val,m.pointer[2].val]) (fun r => r.1.node) Prod.snd
  Assumptions := (Guarded.circuit (stepCircuit limits) inferInstance).Assumptions
  circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h

end SP1Clean.HintNodeOccupancy
