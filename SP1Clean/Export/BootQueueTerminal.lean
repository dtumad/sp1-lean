module

public import SP1Clean.Export.BootQueueSeal

/-! # Queue terminal equations with variable endpoints

Use the original seal's row variables, order comparison and all four
ledger sites. Only the queue lengths and allocation ceiling need inputs
from outside the physical row. The verifier shares the same queue lengths.
-/

public section

open Clean

namespace SP1Clean.Export.BootQueueSeal
open Circuit Air.Flat Semantics HostHintQueue HostHintSnapshot

private abbrev row : Var Seal.Inputs SP1Field := varFromOffset Seal.Inputs 0

/-- Both ticket equations and the original comparison on the private frontier. -/
def constraints (z : Var Counters SP1Field) : List (Expression SP1Field) :=
  [row.1 - 1, row.2.2 - row.1] ++
    ((AddressOrder.circuit.main ⟨row.2.1.allocated, z.ceiling⟩).operations (size Seal.Inputs)).constraints

/-- All seal interactions, in native order and with the original multiplicities. -/
def ports (z : Var Counters SP1Field) : List (AbstractInteraction SP1Field) :=
  [(stateChannel.pulled row.2.1).toRaw,
   (channel.pushed ⟨const (Address.ofNat 0), row.2.1.head, const (Address.ofNat 0)⟩).toRaw,
   (channel.pulled ⟨z.words, const (M := fields 3) 0, const (M := fields 3) 0⟩).toRaw,
   (stateChannel.pushedIf row.2.2 (rebase z.outgoing)).toRaw]

/-- The terminal parameters cannot change the channel inventory. -/
theorem port_names (x y : Var Counters SP1Field) :
    (ports x).map (·.channel.name) = (ports y).map (·.channel.name) := by
  exact Eq.refl _

/-- The verifier opens and closes the same canonical queue states. -/
@[expose] def boundary (z : Var Counters SP1Field) : List (AbstractInteraction SP1Field) :=
  [(stateChannel.pushed (rebase z.incoming)).toRaw, (stateChannel.pulled (rebase z.outgoing)).toRaw]

/-- Embed all four queue counters as constants for both the seal and the verifier. -/
@[expose] def literals (x : Counters SP1Field) : Var Counters SP1Field :=
  ⟨const (M := fields 3) x.incoming, const (M := fields 3) x.outgoing,
   const (M := fields 3) x.words, const (M := fields 3) x.ceiling⟩

private theorem literal_state (x : fields 3 SP1Field) :
    const (rebase x) = rebase (const (M := fields 3) x) := by
  apply ProvableType.toElements_inj_iff.mp
  rw [Clean.const, ProvableType.toElements_fromElements, ProvableType.Clean.const_fields]
  apply Vector.toList_inj.mp
  rw [Vector.toList_map, ProvableStruct.toList_toElements, ProvableStruct.toList_toElements]
  change ([0] ++ ([0] ++ (x.toList ++ (x.toList ++ [])))).map Expression.const =
    [0] ++ ([0] ++ ((x.map Expression.const).toList ++ ((x.map Expression.const).toList ++ [])))
  simp only [List.map_append, List.map_cons, List.map_nil, Vector.toList_map]
  rfl

private theorem literal_end (n : Nat) :
    const (endpoint (p := SP1Prime) n 0) =
      (⟨const (Address.ofNat n), const (M := fields 3) 0, const (M := fields 3) 0⟩ : Var Cursor SP1Field) := by
  apply ProvableType.toElements_inj_iff.mp
  simp only [ProvableType.Clean.const_fields]
  rw [Clean.const, ProvableType.toElements_fromElements]
  apply Vector.toList_inj.mp
  rw [Vector.toList_map, ProvableStruct.toList_toElements, ProvableStruct.toList_toElements]
  unfold endpoint
  generalize Address.ofNat (p := SP1Prime) n = x
  let z : fields 3 SP1Field := 0
  change (x.toList ++ (z.toList ++ (z.toList ++ []))).map Expression.const =
    (x.map Expression.const).toList ++ ((z.map Expression.const).toList ++ ((z.map Expression.const).toList ++ []))
  simp only [List.map_append, List.map_nil, Vector.toList_map]

variable (c : FormalModel.BootClaim) (source target : List Bytes)

theorem constraints_eq :
    (Seal.Allocations.component (p := SP1Prime) target (source.length + c.limits.allocatedHints)).operations.constraints =
      constraints (literals (encode c source target)) := by
  rw [Component.constraints_eq]
  change ((Seal.Allocations.main target (source.length + c.limits.allocatedHints) row).operations
    (size Seal.Inputs)).constraints = _
  simp only [Seal.Allocations.main, circuit_norm, GeneralFormalCircuit.toSubcircuit_constraints,
    FormalAssertion.toSubcircuit_constraints]
  change ((Seal.main target row).operations 10).constraints +++ _ = _
  simp only [Seal.main, circuit_norm, constraints, literals, encode]
  rfl

theorem ports_eq :
    (Seal.Allocations.component (p := SP1Prime) target (source.length + c.limits.allocatedHints)).operations.interactions = ports (literals (encode c source target)) := by
  rw [Seal.Allocations.interactions, Component.interactions_eq]
  change ((Seal.main target row).operations (size Seal.Inputs)).interactions = _
  rw [Seal.ledger, ← rebase_eq, literal_state, literal_end]
  rfl

theorem boundary_eq :
    (HostHintQueueBoundary.closed (p := SP1Prime) source
      (HostHintQueueBoundary.initial target)).operations.interactions =
      boundary (literals (encode c source target)) := by
  change ((HostHintQueueBoundary.main source (HostHintQueueBoundary.initial target) ()).operations
    0).interactions = _
  rw [← rebase_eq]
  unfold HostHintQueueBoundary.main
  rw [← rebase_eq, literal_state, literal_state]
  rfl

end SP1Clean.Export.BootQueueSeal
