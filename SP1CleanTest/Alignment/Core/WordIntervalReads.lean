import SP1Clean.Proofs.Completeness.WordIntervalReads

/-! # Exact source reads for clipped and repeated guest buffers -/

namespace SP1CleanTest.Alignment.WordIntervalReads

open SP1Clean.Semantics SP1Clean.TraceGen.WordIntervalReads

private def memory : ByteMemory := ⟨[(0,1),(7,128),(8,1),(15,128),(24,7)]⟩

/-- The last byte of word one and first byte of word two belong to different runs. -/
example : sourceRows memory 4 ⟨15,2⟩ = [⟨0,2,0x8000000000000001⟩,⟨2,3,0⟩] := by native_decide

/-- An unaligned empty buffer contributes no lookup, including at a change boundary. -/
example : sourceRows memory 4 ⟨23,0⟩ = [] := by native_decide

/-- Repeated reads pay twice. Crossing between adjacent equal words costs one lookup per read. -/
example {p : ℕ} [Fact p.Prime] : (requests (p := p) memory 4 "source" [⟨7,2⟩,⟨7,2⟩,⟨15,2⟩,⟨23,0⟩]).length = 4 := by
  rw [requests_length memory 4 "source" _ (by decide)]
  native_decide

end SP1CleanTest.Alignment.WordIntervalReads
