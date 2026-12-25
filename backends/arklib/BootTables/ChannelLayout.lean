/-
Authors: Devon Tuma
-/
module

public import BootTables.Parameters
public import CleanArkLib.InstallationPlan

/-! # Public capacities of the boot channels

The verifier and terminal tables contain expressions over private endpoints.
Substitution changes their messages and weights. The slot and channel layout is
invariant even on rejected assignments. The changed-memory demand replaces the
corresponding verifier traffic exactly once.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.Parameters
open Circuit Air.Flat Semantics FormalModel BootExecution
open CleanArkLib.TableSystem.Slots

private theorem row_names (a b : BootVerifier.Terms) (x y : Var BootPayload.Measurements SP1Field)
    (i : Nat) (t : Component SP1Field) :
    (RowInstallation.row a x i t).interactions.map (·.channel.name) =
      (RowInstallation.row b y i t).interactions.map (·.channel.name) := by
  simp only [RowInstallation.row]
  split
  · exact BootQueueSeal.port_names ..
  split
  · rfl
  split
  · exact BootPayload.port_names ..
  · rfl

/-- Reference ledger widths, reserved occurrences and disjoint edit inputs. -/
@[expose] def Program.plan (p : Program) : Installation.Plan SP1Field where
  reference := ⟨p.layout, p.row p.parameters, p.channels, p.verifier p.parameters⟩
  headerSize := size SP1PublicIO
  ch := FinalMemoryChange.channel.toRaw
  ports := p.memory

private theorem Program.capacity_eq_of (p : Program) (env : Environment SP1Field) (k : RawChannel SP1Field)
    (rows : ∀ a b i t, (p.row a i t).interactions.map (·.channel.name) =
      (p.row b i t).interactions.map (·.channel.name))
    (names : ∀ a b, (p.verifier a).map (·.channel.name) = (p.verifier b).map (·.channel.name)) :
    p.plan.capacityAt (p.bind env) k = p.plan.capacity k :=
  p.plan.capacityAt_eq (p.bind env) rfl (rows _ _) (names _ _) k

/-- No coefficient in a private message affects the public degree bound. -/
theorem capacity_eq (c : BootClaim) (l : Layout) (env : Environment SP1Field) (k : RawChannel SP1Field) :
    let p := program c l
    p.plan.capacityAt (p.bind env) k = p.plan.capacity k := by
  exact Program.capacity_eq_of (program c l) env k
    (fun _ _ i t => row_names _ _ _ _ i t) (fun _ _ => BootVerifier.names_invariant ..)

end SP1Clean.Export.BootTables.Parameters
