module

import Mathlib.Tactic.IntervalCases
public import Clean.Backends.Program
public import SP1Clean.Soundness.SnapshotMemoryEnsemble
import ToClean.Air.ExpressionScope
import ToClean.Circuit.EmptyChannelInterface

/-! # Scope of the physical source Memory interactions

The original snapshot initializer occupies three tables. Clean's AIR scope checker verifies
that all multiplicities and message limbs read columns of the original table, even when a
wider row is supplied. For RAM, each byte lookup owns its 89 local cells; the seven
subsequent byte lookups in a word also allocate four address cells apiece.
-/

public section

open Clean

namespace SP1Clean.Soundness.SnapshotMemoryEnsemble

open Circuit Air.Flat Channels Semantics
variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

private def InScope {p : ℕ} (width : ℕ) (i : AbstractInteraction (ZMod p)) :=
  Backends.expressionsBadVariable width (i.mult :: i.msg.toList) = none

private def Scoped {p : ℕ} (width : ℕ) (ops : List (AbstractInteraction (ZMod p))) :=
  ∀ i ∈ ops, InScope width i

omit [Fact (2 ^ 17 < p)] [Fact p.Prime] in
private theorem scan_iff (w : ℕ) (ops : List (AbstractInteraction (ZMod p))) :
    Backends.expressionsBadVariable w (ops.flatMap (fun i => i.mult :: i.msg.toList)) = none ↔
      Scoped w ops := by
  simp only [Scoped, InScope, Backends.expressionsBadVariable, List.findSome?_eq_none_iff,
    List.forall_mem_flatMap]

private theorem words (i : Var Word (ZMod p)) (n : ℕ) : ((WordRangeCheck.circuit.main i).operations n).interactions = [] :=
  WordRangeCheck.circuit.base.interactions_eq_nil_of_channels_eq_nil rfl i n

-- A byte lookup publishes one interval and two comparison interactions.
private theorem lookup_scope (m : ByteMemory) (k : String) (i : Var Word (ZMod p)) (n w : ℕ) (fit : n + 89 ≤ w) :
    Scoped w ((InitialMemoryLookup.main m (2 ^ 48) i k).operations n).interactions := by
  simp only [Scoped,InitialMemoryLookup.main, LtOperationUnsigned.compareCircuit, LtOperationUnsigned.compareMain,
    FormalCircuit.toSubcircuit_interactions,circuit_norm,FormalAssertion.toSubcircuit_interactions,
    LtOperationUnsigned.circuit,LtOperationUnsigned.main,U16CompareOperation.circuit,U16CompareOperation.main,
    Circuit.forEach.operations_eq,Gadgets.Equality.main,words,
    List.ofFn_succ,List.ofFn_zero,List.mem_cons,List.not_mem_nil,or_false]
  rintro a (rfl | rfl | rfl)
  all_goals unfold InScope
  all_goals have smaller (x : ℕ) (h : x ≤ n + 88) : x < w := by omega
  all_goals cbv
  all_goals simp (disch := omega) [smaller, List.findSome?, Backends.expressionBadVariable, Option.orElse]

omit [Fact (2 ^ 17 < p)] [Fact p.Prime] in
private theorem scoped_append (w : ℕ) (xs ys : List (AbstractInteraction (ZMod p))) :
    Scoped w (xs ++ ys) ↔ Scoped w xs ∧ Scoped w ys := List.forall_mem_append

private abbrev address : Var Word (ZMod p) :=
  (varFromOffset (OrderedMemoryProvider.RowInput Word) 0 : Var (OrderedMemoryProvider.RowInput Word) (ZMod p)).1.payload

-- The physical word reads the base byte and seven further bytes at a 93-cell stride.
private theorem read_scope (m : ByteMemory) (k : String) :
    Scoped 893 ((InitialMemoryRead.main m (address (p := p)) k).operations 21).interactions := by
  simp only [InitialMemoryRead.main,circuit_norm,FormalAssertion.toSubcircuit_interactions,
    GeneralFormalCircuit.toSubcircuit_interactions,InitialMemoryLookup.circuitNamed,scoped_append]
  refine ⟨lookup_scope _ _ _ _ _ (by decide),?_⟩
  intro a mem
  obtain ⟨ys,yin,amem⟩ := List.mem_flatten.mp mem
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp yin
  change a ∈ _ ++ _ at amem
  have parts := List.mem_append.mp amem
  rcases parts with add | lookup
  · have jbound := j.isLt
    generalize offsetEq : 110 + j.val * 93 = offset at add
    simp only [AddOperation.circuit,AddOperation.main,circuit_norm,List.mem_cons,List.not_mem_nil,or_false] at add
    repeat' obtain (rfl | add) := add
    all_goals unfold InScope
    all_goals cbv
    all_goals have smaller (x : ℕ) (bound : x ≤ 892) : x < 893 := by omega
    all_goals simp (disch := omega) [smaller,List.findSome?,Backends.expressionBadVariable]
  · apply lookup_scope _ _ _ _ 893 _ a lookup
    have := j.isLt
    omega

omit [Fact (2 ^ 17 < p)] [Fact p.Prime] in
private theorem scoped_guard (w : ℕ) (e : Expression (ZMod p)) (scope : Backends.expressionBadVariable w e = none)
    (xs : List (AbstractInteraction (ZMod p))) (checked : Scoped w xs) : Scoped w (xs.map (AbstractInteraction.guard e)) := by
  intro i member
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp member
  have elements := checked old used
  unfold InScope at elements ⊢
  simp only [Backends.expressionsBadVariable, List.findSome?_eq_none_iff,List.forall_mem_cons] at elements ⊢
  exact ⟨(Backends.expressionBadVariable_mul ..).mpr ⟨scope, elements.1⟩, elements.2⟩

omit [Fact (2 ^ 17 < p)] [Fact p.Prime] in
/-- The RAM activity bit is a column of the original row. -/
theorem ram_selector : Backends.expressionBadVariable 893
    (varFromOffset (OrderedMemoryProvider.RowInput Word) 0 : Var (OrderedMemoryProvider.RowInput Word) (ZMod p)).2 = none := by
  simp only [circuit_norm]
  rfl

private theorem source_ram_word (s : MemorySnapshot) :
    Scoped 893 (((InitialMemoryRead.circuit (p := p) s.memory).main address).operations 21).interactions :=
  read_scope s.memory _

private theorem address_scope :
    Scoped 893 ((AddressOperation.circuit.main (SnapshotRamProvider.addressInput (address (p := p)))).operations 761).interactions := by
  simp only [Scoped,AddressOperation.circuit,AddressOperation.main,AddrAddOperation.circuit,AddrAddOperation.main,
      FormalAssertion.toSubcircuit_interactions,Gadgets.Equality.main,Circuit.forEach.operations_eq,
      List.ofFn_succ,List.ofFn_zero,circuit_norm,List.mem_cons,List.not_mem_nil,or_false]
  intro a h
  repeat' obtain (rfl | h) := h
  all_goals unfold InScope
  all_goals cbv

@[local cbv_eval] private theorem seven : Vector.finRange 7 = #v[0,1,2,3,4,5,6] := by
  ext i h
  rw [Vector.getElem_finRange]
  interval_cases i <;> rfl

private theorem message_scope (s : MemorySnapshot) :
    InScope 893 (memoryChannel.pushed (SnapshotRamProvider.message
      (AddressOperation.circuit.output (SnapshotRamProvider.addressInput (address (p := p))) 761)
      ((InitialMemoryRead.circuit s.memory).output address 21))).toRaw := by
  unfold InScope
  simp only [SnapshotRamProvider.message,FormalCircuitBase.output,AddressOperation.circuit,InitialMemoryRead.circuit,
      InitialMemoryRead.circuitNamed,InitialMemoryRead.elaborated,SnapshotRamProvider.addressInput,circuit_norm]
  cbv

private theorem snapshot_ram_child (s : MemorySnapshot) :
    Scoped 893 (((SnapshotRamProvider.circuit s).main (address (p := p))).operations 21).interactions := by
  simp only [SnapshotRamProvider.circuit,SnapshotRamProvider.main,circuit_norm,GeneralFormalCircuit.toSubcircuit_interactions,
    scoped_append]
  refine ⟨source_ram_word s,address_scope,?_⟩
  intro a h
  obtain rfl := List.mem_singleton.mp h
  exact message_scope s

/-- Width of the RAM provider before adding spatial gap columns. -/
theorem ram_width (s : MemorySnapshot) : (viewFor (p := p) s .ram).component.width = 893 := by
  rw [Component.width,GeneralFormalCircuit.size_eq]
  rfl

-- The link follows the payload. Its interactions only read the 16 link cells,
-- irrespective of how many witnesses the payload circuit allocated.
private theorem link_scope (Payload : TypeMap) [ProvableType Payload] (offset width : ℕ)
    (fits : size Payload + 16 ≤ width) :
    let row : Var (OrderedMemoryProvider.RowInput Payload) (ZMod p) :=
      varFromOffset (OrderedMemoryProvider.RowInput Payload) 0
    Scoped width ((OrderedBoundary.main channelName row.1.link).operations offset).interactions := by
  intro row
  simp only [row, Scoped, OrderedBoundary.main, circuit_norm,
    FormalAssertion.toSubcircuit_interactions, LtOperationUnsigned.circuit, LtOperationUnsigned.main,
    U16CompareOperation.circuit, U16CompareOperation.main, Circuit.forEach.operations_eq,
    Gadgets.Equality.main, words, List.ofFn_succ, List.ofFn_zero, List.mem_cons, List.not_mem_nil,
    or_false]
  intro a h
  repeat' obtain (rfl | h) := h
  all_goals unfold InScope
  all_goals generalize hs : size Payload = n at fits ⊢
  all_goals have smaller (x : ℕ) (h : x ≤ n + 15) : x < width := by omega
  all_goals cbv
  all_goals simp (disch := omega) [smaller, Backends.expressionBadVariable, List.findSome?]

private theorem ram_scope (s : MemorySnapshot) :
    let c := (viewFor (p := p) s .ram).component
    Backends.expressionsBadVariable c.width (c.operations.interactions.flatMap (fun i => i.mult :: i.msg.toList)) = none := by
  intro c
  rw [show c.width = 893 from ram_width s, Component.interactions_eq, scan_iff]
  simp only [c,viewFor,ramView,OrderedMemoryEnsemble.providerView,Component.rowOperations,
    OrderedMemoryProvider.circuit,Guarded.circuit,Guarded.main_interactions]
  refine scoped_guard 893 _ ?_ _ ?_
  · exact ram_selector
  simp only [OrderedMemoryProvider.activeCircuit,OrderedMemoryProvider.main,circuit_norm,
    FormalAssertion.toSubcircuit_interactions,GeneralFormalCircuit.toSubcircuit_interactions,scoped_append]
  refine ⟨snapshot_ram_child s,?_,?_⟩
  · exact link_scope (p := p) Word 765 893 (by decide)
  · simp only [Scoped,AddOperation.circuit,AddOperation.main,circuit_norm,List.mem_cons,List.not_mem_nil,or_false]
    intro a h
    repeat' obtain (rfl | h) := h
    all_goals unfold InScope
    all_goals cbv

private theorem register_child (s : MemorySnapshot) :
    let row := varFromOffset (F := ZMod p) (OrderedMemoryProvider.RowInput SnapshotRegisterProvider.Inputs) 0
    Scoped 150 (((SnapshotRegisterProvider.circuit s).main row.1.payload).operations 22).interactions := by
    intro row
    simp only [row, Scoped, SnapshotRegisterProvider.circuit, SnapshotRegisterProvider.main, circuit_norm,
      List.mem_cons, List.not_mem_nil, or_false]
    intro a h
    repeat' obtain (rfl | h) := h
    all_goals unfold InScope
    all_goals cbv

omit [Fact (2 ^ 17 < p)] [Fact p.Prime] in
/-- The register activity bit is a column of the original row. -/
theorem register_selector : Backends.expressionBadVariable 150
    (varFromOffset (F := ZMod p) (OrderedMemoryProvider.RowInput SnapshotRegisterProvider.Inputs) 0).2 = none := by
  simp only [circuit_norm]
  rfl

private theorem register_scope (s : MemorySnapshot) :
    let c := (viewFor (p := p) s .registers).component
    Backends.expressionsBadVariable c.width (c.operations.interactions.flatMap (fun i => i.mult :: i.msg.toList)) = none := by
  intro c
  rw [show c.width = 150 from rfl, Component.interactions_eq, scan_iff]
  simp only [c, viewFor, registerView, OrderedMemoryEnsemble.providerView, Component.rowOperations,
    OrderedMemoryProvider.circuit, Guarded.circuit, Guarded.main_interactions]
  refine scoped_guard 150 _ register_selector _ ?_
  simp only [OrderedMemoryProvider.activeCircuit, OrderedMemoryProvider.main, circuit_norm,
    FormalAssertion.toSubcircuit_interactions, GeneralFormalCircuit.toSubcircuit_interactions, scoped_append]
  refine ⟨register_child s, link_scope (p := p) SnapshotRegisterProvider.Inputs 22 150 (by decide), ?_⟩
  · simp only [Scoped, AddOperation.circuit, AddOperation.main, circuit_norm, List.mem_cons,
      List.not_mem_nil, or_false]
    intro a h
    repeat' obtain (rfl | h) := h
    all_goals unfold InScope
    all_goals cbv

private theorem terminal_scope (s : MemorySnapshot) :
    let c := (viewFor (p := p) s .terminal).component
    Backends.expressionsBadVariable c.width (c.operations.interactions.flatMap (fun i => i.mult :: i.msg.toList)) = none := by
  intro c
  rw [show c.width = 140 from rfl, Component.interactions_eq, scan_iff]
  simp only [c,viewFor,terminalView,OrderedMemoryEnsemble.terminalView,Component.rowOperations,
    OrderedBoundaryEnd.circuit,OrderedBoundaryEnd.main,OrderedBoundary.circuit,OrderedBoundary.main,circuit_norm,
    FormalAssertion.toSubcircuit_toFlat,GeneralFormalCircuit.toSubcircuit_toFlat,
    LtOperationUnsigned.circuit,LtOperationUnsigned.main,U16CompareOperation.circuit,U16CompareOperation.main,
    Circuit.forEach.operations_eq,FlatOperation.interactions_append,
    Gadgets.Equality.main,words]
  simp only [Scoped, List.ofFn_succ, List.ofFn_zero, FlatOperation.interactions, circuit_norm]
  rintro a (rfl | rfl | rfl) <;> unfold InScope <;> cbv

/-- The upstream lowering check accepts the original width for every source row
multiplicity and message limb. This covers inactive and zero-count occurrences too. -/
theorem interaction_scope (s : MemorySnapshot) (id : TableId) :
    let c := (viewFor (p := p) s id).component
    Backends.expressionsBadVariable c.width
      (c.operations.interactions.flatMap (fun i => i.mult :: i.msg.toList)) = none := by
  cases id with
  | registers => exact register_scope s
  | ram => exact ram_scope s
  | terminal => exact terminal_scope s

end SP1Clean.Soundness.SnapshotMemoryEnsemble
