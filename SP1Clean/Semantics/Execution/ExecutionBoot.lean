module

public import SP1Clean.Semantics.Execution.ExecutionPath
public import SP1Clean.Semantics.Execution.Boot

/-! # Boot and HALT as endpoint conditions on local paths

The boot constructor supplies the checked image's complete initial Sail state and the finite host
inputs, with empty outputs/requests and zero commitment banks. It is one possible local boundary.
Joining local segments and then fixing these endpoints gives the boot-to-HALT corollary without
changing the transition relation. These are semantic composition theorems; authenticating the
boundaries of separate AIR witnesses remains an obligation of the native capstone.
-/

@[expose] public section

namespace SP1Clean.Semantics

open SP1Clean.Machine SP1Clean.Soundness.Target

/-- The finite external inputs fixed at boot. Later shard boundaries carry their remaining state. -/
structure HostInputs where
  hints : List Bytes := []
  replies : List HookReply := []
deriving DecidableEq, Repr

def HostInputs.initialHost (input : HostInputs) : HostState :=
  { io.hints := input.hints, replies := input.replies }

/-- Native boot is a particular complete local boundary, not a condition on every shard. -/
noncomputable def ProgramImage.executionBoot (image : ProgramImage) (input : HostInputs) :
    ExecutionState :=
  ⟨image.initialSailState, input.initialHost, 1⟩

@[simp] theorem ProgramImage.executionBoot_running (image : ProgramImage) (input : HostInputs) :
    (image.executionBoot input).host.exitCode = none := rfl

/-- A boot-to-HALT run is a local segment with the two distinguished endpoint conditions. -/
def BootToHalt (policy : HostPolicy) (image : ProgramImage) (valid : image.Valid)
    (input : HostInputs) (steps : ℕ) (target : ExecutionState) (exit : BitVec 32) : Prop :=
  (executionSystem policy (image.toGuestProgram valid)).ReachableIn steps (image.executionBoot input) target ∧
    target.host.exitCode = some exit

/-- Forget the labels of an actual trace without changing the committed program or endpoint. -/
theorem BootToHalt.of_path {policy : HostPolicy} {image : ProgramImage} (valid : image.Valid)
    {input : HostInputs} {events : List ExecutionEvent} {target : ExecutionState} {exit : BitVec 32}
    (path : ExecutionPath policy image.program (image.executionBoot input) events target)
    (halted : target.host.exitCode = some exit) :
    BootToHalt policy image valid input events.length target exit := by
  rw [image.program_eq valid] at path
  exact ⟨path.reachableIn, halted⟩

/-- Shard composition gives boot-to-HALT by selecting endpoints; no shard-local boot premise is
introduced for the continuation. The combined run need not fit inside a single shard. -/
theorem BootToHalt.of_segments {policy : HostPolicy} {image : ProgramImage} {valid : image.Valid}
    {input : HostInputs} {m n : ℕ} {middle target : ExecutionState} {exit : BitVec 32}
    (first : (executionSystem policy (image.toGuestProgram valid)).ReachableIn m (image.executionBoot input) middle)
    (last : (executionSystem policy (image.toGuestProgram valid)).ReachableIn n middle target)
    (halted : target.host.exitCode = some exit) :
    BootToHalt policy image valid input (m + n) target exit :=
  ⟨first.add last, halted⟩

end SP1Clean.Semantics
