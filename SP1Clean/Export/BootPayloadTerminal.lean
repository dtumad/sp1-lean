module

public import SP1Clean.Export.BootPayload
import ToClean.Circuit.SubcircuitProjection

/-! # Public payload terminal equations

The endpoint check on the original measurements must be justified before
specialization. The replacement checks both sums and their bounds in the
opening, leaving only a zero constant, the ticket, the private rank and the
same two cut messages in the physical row.
-/

public section

open Clean

namespace SP1Clean.Export.BootPayload
open Circuit Air.Flat BoundaryPayload
private abbrev row : Var Endpoints SP1Field := varFromOffset Endpoints 0

/-- All rank and ticket constraints at the native auxiliary offset. -/
def constraints : List (Expression SP1Field) :=
  (.const 0) :: (row.2 - 1) ::
    ((WordRangeCheck.circuit.main (Address.asWord row.1)).operations (size Endpoints)).constraints

/-- One final pull at the private rank and one zero-rank initial push. -/
def ports (z : Var Measurements SP1Field) : List (AbstractInteraction SP1Field) :=
  [(cutChannel.pulled (row.1, z.2)).toRaw,
    (cutChannel.pushedIf row.2 (const (Address.ofNat 0), z.1)).toRaw]

/-- The terminal parameters cannot change the channel inventory. -/
theorem port_names (x y : Var Measurements SP1Field) :
    (ports x).map (·.channel.name) = (ports y).map (·.channel.name) := by
  exact Eq.refl _

variable {limit a b : Nat}

theorem constraints_eq (fits : EndpointsFit limit a b) :
    (endpointsComponent (p := SP1Prime) limit a b).operations.constraints = constraints := by
  rw [Component.constraints_eq]
  change ((endpointsMain limit a b row).operations (size Endpoints)).constraints = _
  simp only [endpointsMain, constraints, ite_eq_left fits, circuit_norm]

theorem ports_eq {z : Measurements SP1Field} (measured : Measured limit a b z) :
    (endpointsComponent (p := SP1Prime) limit a b).operations.interactions =
      ports (const (M := fields 3) z.1, const (M := fields 3) z.2) := by
  have silent (x : Var Word SP1Field) (n : Nat) :
      FlatOperation.interactions (WordRangeCheck.circuit.toSubcircuit n x).ops.toFlat = [] := by
    rw [FormalAssertion.toSubcircuit_interactions]
    exact WordRangeCheck.circuit.base.interactions_eq_nil_of_channels_eq_nil rfl x n
  rw [Component.interactions_eq, measured.2]
  change ((endpointsMain limit a b row).operations (size Endpoints)).interactions = _
  simp only [endpointsMain, circuit_norm, silent, ports]

theorem eval_ports (env : Environment SP1Field) (z : Var Measurements SP1Field) :
    let row : Var Endpoints SP1Field := varFromOffset Endpoints 0
    (ports z).map (AbstractInteraction.eval env) =
      [cutChannel.pulledValue ((eval env row).1, (eval env z).2),
       cutChannel.pushedIfValue (eval env row).2 (Address.ofNat 0, (eval env z).1)] := by
  intro row
  simp only [ports, List.map_cons, List.map_nil, Channel.eval_pulled, Channel.eval_pushedIf]
  simp only [row, circuit_norm, Vector.map_id_fun', id_eq]

end SP1Clean.Export.BootPayload
