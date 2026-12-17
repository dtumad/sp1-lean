module

public import SP1Clean.Native.Operations.HintQueueSeal
public import SP1Clean.Native.Operations.CumulativeBudget
import ToClean.Circuit.EmptyChannelInterface
import ToClean.Circuit.SubcircuitProjection

/-! # Checking the historical allocation frontier at the outgoing queue seal

The queue's mandatory singleton already authenticates the complete final private state.
Its allocation frontier includes the incoming inventory and every fresh node, including
nodes subsequently consumed. Compare that same frontier once against the public allowance.
The queue supplies canonical limbs. The comparison uses local cells and adds no channel.
-/

public section

open Clean

namespace SP1Clean.HostHintSnapshot.Seal.Allocations
open Circuit Air.Flat Semantics

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Preserve the seal and check the exact three frontier cells from its authenticated state. -/
@[expose] def main (hints : List Bytes) (limit : ℕ) (r : Var Inputs (ZMod p)) : Circuit (ZMod p) Unit := do
  let _ ← (Seal.circuit hints) r
  assertion AddressOrder.circuit ⟨r.2.1.allocated, const (CumulativeBudget.ceiling limit)⟩

instance elaborated (hints : List Bytes) (limit : ℕ) :
    ElaboratedCircuit (ZMod p) Inputs unit (main hints limit) := by
  unfold main
  elaborate_circuit

/-- The existing seal's ticket checks, plus the natural upper bound on its canonical frontier. -/
@[expose] def circuit (hints : List Bytes) (limit : ℕ) : GeneralFormalCircuit (ZMod p) Inputs unit where
  name := Seal.name
  main := main hints limit
  elaborated := elaborated hints limit
  Spec r _ _ := (r.1 = 1 ∧ r.2.2 = 1) ∧
    (Address.Bounded r.2.1.allocated → Address.toNat r.2.1.allocated ≤ limit)
  ProverAssumptions r _ _ := (r.1 = 1 ∧ r.2.2 = 1) ∧ CumulativeBudget.Spec limit r.2.1.allocated
  channelsWithRequirements := (Seal.circuit hints).channelsWithRequirements
  soundness := by
    circuit_proof_start [main, Seal.circuit, AddressOrder.circuit]
    subst input
    simp only [Vector.map_id'] at h_holds
    obtain ⟨ticket,order⟩ := h_holds
    refine ⟨ticket, fun bounded => (CumulativeBudget.within bounded limit).mp ?_⟩
    exact order ⟨bounded, Address.bounded_ofNat _⟩
  completeness := by
    circuit_proof_start [main, Seal.circuit, AddressOrder.circuit]
    subst input
    simp only [Vector.map_id']
    obtain ⟨ticket,bounded,limitOk⟩ := h_assumptions
    exact ⟨ticket, ⟨bounded, Address.bounded_ofNat _⟩, (CumulativeBudget.within bounded limit).mpr limitOk⟩

/-- The fixed registration and private witness inputs are those of the original queue seal. -/
@[expose] def component (hints : List Bytes) (limit : ℕ) : Component (ZMod p) where
  circuit := circuit hints limit
  generation := .preallocated Seal.generation

/-- Twenty local comparison cells are appended to the single seal row. -/
theorem width (hints : List Bytes) (limit : ℕ) :
    (component (p := p) hints limit).width = (Seal.component (p := p) hints).width + 20 := rfl

/-- The full raw interaction inventory is the original seal's four signed occurrences. -/
theorem interactions (hints : List Bytes) (limit : ℕ) :
    (component (p := p) hints limit).operations.interactions = (Seal.component (p := p) hints).operations.interactions := by
  rw [Component.interactions_eq,Component.interactions_eq]
  change ((main hints limit _).operations _).interactions = ((Seal.main hints _).operations _).interactions
  have silent (pair : Var AddressOrder.Inputs (ZMod p)) (offset : ℕ) :
      ((AddressOrder.circuit.main pair).operations offset).interactions = [] :=
    AddressOrder.circuit.base.interactions_eq_nil_of_channels_eq_nil rfl pair offset
  simp only [main,circuit_norm,
    FormalAssertion.toSubcircuit_interactions,silent,List.append_nil]
  exact GeneralFormalCircuit.toSubcircuit_interactions (Seal.circuit hints)

/-- No legacy lookup or extra shared-table demand is needed for the comparison. -/
theorem lookups (hints : List Bytes) (limit : ℕ) :
    (component (p := p) hints limit).operations.lookups = [] := by
  rw [Component.lookups_eq]
  change ((main hints limit _).operations _).lookups = []
  simp [main,AddressOrder.circuit,AddressOrder.main,AddressOrder.orderMain,Gadgets.IsZeroField.circuit,
    Gadgets.ToBits.rangeCheck,Gadgets.toBits,Gadgets.ToBits.main,Gadgets.Equality.circuit,Gadgets.Equality.main,circuit_norm,Operations.lookups]
  exact (GeneralFormalCircuit.toSubcircuit_lookups (Seal.circuit hints) _ _).trans (by rfl)

end SP1Clean.HostHintSnapshot.Seal.Allocations
