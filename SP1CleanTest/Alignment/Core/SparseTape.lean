module

import SP1Clean.Proofs.Completeness.SparseTape
public import SP1CleanTest.Core.SparseTape

/-! # The mixed sparse regression realizes an encoded official path -/

public section

namespace SP1CleanTest.Alignment.Core.SparseTape
open SP1Clean SP1Clean.Semantics SP1CleanTest.Core.SparseTape

/-- The computed observations are shared by the complete official Sail/host endpoint. -/
theorem mixed_path :
    ∃ final : ExecutionSnapshot, ExecutionPath policy image.program source.realize tape final.realize ∧
      ExecutionPath.Encoded policy image.program source.realize tape ∧ observed final = true := by
  have ran := mixed_replay
  rw [Option.any_eq_true] at ran
  obtain ⟨final, ran, observations⟩ := ran
  obtain ⟨path, encoded⟩ := (TraceGen.SparseTape.replayNative?_iff SP1Prime image source _ tape source_valid).mp
    ⟨final, ran, rfl⟩
  exact ⟨final, path, encoded, observations⟩

end SP1CleanTest.Alignment.Core.SparseTape
