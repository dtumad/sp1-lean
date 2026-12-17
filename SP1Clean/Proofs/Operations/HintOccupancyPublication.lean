module

public import SP1Clean.Proofs.Operations.WriteAllocation
public import ToClean.Air.EnsembleRelabel
public import ToClean.Circuit.Receipt

/-! # One suffix-occupancy obligation per physical allocation

The guarded allocator issues a unit ticket for each node it creates, even when the
node has no future reader. Its receipt contains all the pointer, tail and length
cells from the same allocation. Padding contributes a zero-multiplicity occurrence.
-/

public section

open Clean

namespace SP1Clean.HintNodeOccupancy

open Circuit Air.Flat Semantics.HintQueue

/-- Every fresh node needs its own suffix-occupancy check. -/
@[expose] def nodeTicket {p : ℕ} : Channel (ZMod p) NodeRecord where
  name := "sp1.native.hint_suffix_node"
  Guarantees _ _ := True

namespace AllocationSource

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- Original guarded allocation columns, including the activity flag. -/
abbrev Input := ProvablePair WriteAllocation.Step field

private abbrev old : GeneralFormalCircuit (ZMod p) Input unit := Guarded.circuit WriteAllocation.stepCircuit inferInstance

private def projection : Circuit.Receipt.Projection (ZMod p) Input NodeRecord where
  gate r _ := r.2
  message r _ := r.1.node.node

/-- Decorate the allocator without changing its row layout or generation key. -/
def component : Component (ZMod p) where
  circuit := Circuit.Receipt.circuit old nodeTicket (fun _ _ => trivial) projection
  generation := WriteAllocation.stepComponent.generation
  Assumptions := (WriteAllocation.stepComponent (p := p)).Assumptions
  circuit_assumptions_of_assumptions := (WriteAllocation.stepComponent (p := p)).circuit_assumptions_of_assumptions

theorem channels : (component (p := p)).circuit.channels =
    (WriteAllocation.stepComponent (p := p)).circuit.channels ++ [nodeTicket.toRaw] := by
  change _ ++ (_ ++ _) = (_ ++ _) ++ _
  rw [List.append_assoc]
  rfl

/-- All old ledgers and constraints use exactly the original physical rows. -/
theorem sameRows : Component.SameRows (fun ch => ch ≠ nodeTicket.toRaw)
    (component (p := p)) WriteAllocation.stepComponent where
  name := rfl
  width := rfl
  fixed := rfl
  constraints := Circuit.Receipt.constraints _ _ (fun _ _ => trivial) projection
  lookups := Circuit.Receipt.lookups _ _ (fun _ _ => trivial) projection
  interactions := Circuit.Receipt.interactions _ _ (fun _ _ => trivial) projection

omit [Fact (2^17 < p)] in
private theorem projected (env : Environment (ZMod p)) (r : Var Input (ZMod p)) (n : ℕ) (v : Input (ZMod p))
    (known : eval env r = v) :
    [nodeTicket.pushedIfValue (eval env (projection.gate r n)) (eval env (projection.message r n))] =
      [nodeTicket.pushedIfValue v.2 v.1.node.node] := by
  subst v
  simp only [Input, projection, circuit_norm]

private theorem ticket_fresh : nodeTicket.toRaw ∉ (WriteAllocation.stepComponent (p := p)).circuit.channels := by
  intro h
  change nodeTicket.toRaw ∈ (Guarded.circuit WriteAllocation.stepCircuit WriteAllocation.stepSupported).channels at h
  have known : nodeTicket.toRaw = (Channels.byteChannel (p := p)).toRaw ∨
      nodeTicket.toRaw = (WriteAllocation.cursorChannel (p := p)).toRaw ∨
      nodeTicket.toRaw = (WriteEffects.recordChannel (p := p)).toRaw ∨
      nodeTicket.toRaw = (HostHintQueue.nodeChannel (p := p)).toRaw ∨
      nodeTicket.toRaw = (WriteAllocation.contentsChannel (p := p)).toRaw := by
    simpa [GeneralFormalCircuit.channels, WriteAllocation.stepCircuit, WriteAllocation.stepElaborated,
      HintNodeAllocate.circuit, HintNodeAllocate.elaborated,AddrAddOperation.circuit, AddressOrder.circuit,
      AddressOrder.elaborated, AddressSum.circuit, AddressSum.elaborated, circuit_norm,or_comm,or_assoc,or_left_comm] using h
  rcases known with h|h|h|h|h <;>
    have names := congrArg RawChannel.name h <;>
    simp [nodeTicket,Channels.byteChannel,WriteAllocation.cursorChannel,WriteEffects.recordChannel,
      HostHintQueue.nodeChannel,WriteAllocation.contentsChannel,circuit_norm] at names

attribute [local irreducible] valueFromOffset varFromOffset

/-- The exact physical signed occurrence, with no charge based on a node's future uses. -/
theorem issued (env : Environment (ZMod p)) :
    let r := valueFromOffset Input 0 env
    component.operations.interactionValuesWith nodeTicket.toRaw env =
      [nodeTicket.pushedIfValue r.2 r.1.node.node] := by
  apply (Circuit.Receipt.row_receipt (Input := Input) old nodeTicket (fun _ _ => trivial) projection ticket_fresh env).trans
  exact projected env _ _ _ (eval_varFromOffset_valueFromOffset Input 0 env)

end AllocationSource
end SP1Clean.HintNodeOccupancy
