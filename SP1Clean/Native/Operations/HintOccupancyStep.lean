module

public import SP1Clean.Native.Operations.HintOccupancySource
public import SP1Clean.Proofs.Operations.HintOccupancyPublication

/-! # Publishing suffix totals at a newly allocated hint node

One checked row consumes the allocator's complete node ticket and the tail's
authenticated totals. The resulting receipt is published with the number of
later allocations that actually point to this node. The arithmetic still runs
when this count is zero.
-/

public section

open Clean

namespace SP1Clean.HintNodeOccupancy

open Circuit Air.Flat Semantics Semantics.HintQueue

/-- All witnessed totals are bound to the immutable pointers in one allocation ticket. -/
structure Step (F : Type) where
  /-- Record shared with a real guarded WRITE allocation. -/
  node : NodeRecord F
  /-- Live suffix reached through the tail. -/
  prior : Totals F
  /-- Live suffix rooted at the new node. -/
  next : Totals F
  /-- Number of later nodes with this parent. -/
  readers : F
deriving ProvableStruct
provable_struct_eval_lemmas Step

/-- Tail pointer and totals consumed by this allocation. -/
@[expose] def Step.parent {F} (r : Step F) : Receipt F := ⟨r.node.tail,r.prior⟩

/-- New pointer and totals available to later allocations. -/
@[expose] def Step.child {F} (r : Step F) : Receipt F := ⟨r.node.pointer,r.next⟩

/-- The allocator constrains the high length limb to zero. -/
@[expose] def Step.update {F} (r : Step F) : Inputs F :=
  ⟨r.prior,#v[r.node.length[0],r.node.length[1],r.node.length[2]],r.next⟩

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- Exact natural suffix recurrence and canonical outgoing pointer. -/
@[expose] def Step.Valid (limits : ResourceLimits) (r : Step (ZMod p)) : Prop :=
  Address.Bounded r.node.pointer ∧ r.parent.Bounded ∧ Spec limits r.update

/-- Read an authentic parent, check the two public ceilings, and fund the new receipt. -/
@[expose] def stepMain (limits : ResourceLimits) (r : Var Step (ZMod p)) : Circuit (ZMod p) Unit := do
  nodeTicket.pull r.node
  channel.pull r.parent
  assertion WordRangeCheck.circuit (Address.asWord r.node.pointer)
  assertion (circuit limits) r.update
  channel.emit r.readers r.child

instance stepElaborated (limits : ResourceLimits) : ElaboratedCircuit (ZMod p) Step unit (stepMain limits) := by
  unfold stepMain
  elaborate_circuit

omit [Fact (2^17 < p)] in
private theorem eval_word (env : Environment (ZMod p)) (a : fields 3 (Expression (ZMod p))) :
    eval env (Address.asWord a) = Address.asWord (eval env a) := by simp only [Address.asWord,circuit_norm]

/-- Local statement derived from the parent lookup and allocation cells. -/
@[expose] def stepCircuit (limits : ResourceLimits) : GeneralFormalCircuit (ZMod p) Step unit where
  name := "sp1.native.hint_suffix_step"
  main := stepMain limits
  elaborated := stepElaborated limits
  computableWitnesses := by computable_witnesses [Step.parent,Step.child,Step.update,Address.asWord]
  Spec r _ _ := r.Valid limits
  ProverAssumptions r _ _ := r.Valid limits
  channelsWithRequirements := [nodeTicket.toRaw,channel.toRaw]
  soundness := by
    circuit_proof_start [stepMain,WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,
      circuit,nodeTicket,channel,Step.parent,Step.child,Step.update,eval_word]
    obtain ⟨parent,word,advance⟩ := h_holds
    have pointer := Address.bounded_of_isU64_asWord word
    have valid := advance parent.2.1
    exact ⟨⟨pointer,parent,valid⟩,fun _ => ⟨pointer,valid.countBounded,valid.bytes.2.2.1⟩⟩
  completeness := by
    circuit_proof_start [stepMain,WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,
      circuit,nodeTicket,channel,Step.parent,Step.child,Step.update,eval_word]
    obtain ⟨pointer,parent,valid⟩ := h_assumptions
    exact ⟨parent,Address.isU64_asWord pointer,parent.2.1,valid⟩

end SP1Clean.HintNodeOccupancy
