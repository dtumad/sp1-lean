module

public import SP1Clean.Export.NativeProgramCounter

/-! # Public read ceilings of the event-counted native shard

A snapshot carries zero cumulative byte reads. The public boundary verifier and the
installed Program counter therefore admit the identical raw ensemble at every read ceiling.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard
open Circuit Air.Flat Semantics Soundness FixedProgramProvider

local instance : Fact (2 < SP1Prime) := ⟨by decide⟩

private theorem endpoint_fits (limits : ResourceLimits) (s : ExecutionSnapshot) (n : ℕ) :
    s.resources.Fits {limits with readBytes := n} ↔ s.resources.Fits limits := by
  constructor <;> intro fits kind <;> cases kind <;> first | exact Nat.zero_le _ | exact fits _

private theorem endpoint_bounds (limits : ResourceLimits) (s t : ExecutionSnapshot) (n : ℕ) :
    ResourceBoundary.Bounds {limits with readBytes := n} s t ↔ ResourceBoundary.Bounds limits s t := by
  simp only [ResourceBoundary.Bounds,endpoint_fits]

private theorem install_eq (base : Ensemble SP1Field SP1PublicIO) (limits : ResourceLimits) (s t : ExecutionSnapshot) (n : ℕ) :
    ResourceEnsemble.install {limits with readBytes := n} s t base = ResourceEnsemble.install limits s t base := by
  have bounds := endpoint_bounds limits s t n
  let a := ResourceBoundary.checker (p := SP1Prime) {limits with readBytes := n} s t
  let b := ResourceBoundary.checker (p := SP1Prime) limits s t
  have prog : a.program base = b.program base := by
    unfold PublicVerifier.program
    congr 1
    funext input data
    exact propext (and_congr_left fun _ => bounds)
  change a.install base = b.install base
  unfold PublicVerifier.install
  congr 1
  exact congrArg (Verifier.Program.andThen base.verifier) prog

private theorem attach_eq {a b : Ensemble SP1Field SP1PublicIO} (image : ProgramImage)
    (x : TableSlot a.tables (Preprocessed.component image)) (y : TableSlot b.tables (Preprocessed.component image))
    (n : ℕ) (same : a = b) (index : x.index.val = y.index.val) :
    ProgramCounterInstallation.assembly a image x n = ProgramCounterInstallation.assembly b image y n := by
  subst b
  have eq : x = y := by
    cases x
    cases y
    congr 1
    exact Fin.ext index
  rw [eq]

/-- Changing the independent read ceiling preserves every table, verifier assertion and
channel of the 119-table installation, including its event counter. -/
theorem withEventCounter_readBytes (ctx : InstalledAssembly.Context) (n : ℕ) :
    withEventCounter {ctx with limits.readBytes := n} = withEventCounter ctx :=
  attach_eq _ _ _ _ (install_eq _ _ _ _ _) rfl

end SP1Clean.Export.NativeShard
