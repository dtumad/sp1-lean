module

meta import SP1Clean.Proofs.Completeness.QuietWordIntervals
public import SP1Clean.Proofs.Completeness.QuietWordIntervals

/-! # Exact source reads for clipped and repeated guest buffers -/

public section

namespace SP1CleanTest.Alignment.WordIntervalReads

open SP1Clean.Semantics SP1Clean.TraceGen.WordIntervalReads

def memory : ByteMemory := ⟨[(0,1),(7,128),(8,1),(15,128),(24,7)]⟩

/-- The last byte of word one and first byte of word two belong to different runs. -/
example : sourceRows memory 4 ⟨15,2⟩ = [⟨0,2,0x8000000000000001⟩,⟨2,3,0⟩] := by native_decide

/-- An unaligned empty buffer contributes no lookup, including at a change boundary. -/
example : sourceRows memory 4 ⟨23,0⟩ = [] := by native_decide

/-- Repeated reads pay twice. Crossing between adjacent equal words costs one lookup per read. -/
example {p : ℕ} [Fact p.Prime] : (requests (p := p) memory 4 "source" [⟨7,2⟩,⟨7,2⟩,⟨15,2⟩,⟨23,0⟩]).length = 4 := by
  rw [requests_length memory 4 "source" _ (by decide)]
  native_decide

/-- A touched middle cell splits two otherwise identical constant ranges. -/
example : (SP1Clean.TraceGen.QuietWordIntervals.partition ⟨[]⟩ 5 {2}).rows =
    [⟨0,2,some 0⟩,⟨2,3,none⟩,⟨3,5,some 0⟩] := by native_decide

/-- Two adjacent genuine accesses share a history region, even when the source changes there. -/
example : (SP1Clean.TraceGen.QuietWordIntervals.partition memory 4 {1,2}).rows =
    [⟨0,1,some 0x8000000000000001⟩,⟨1,3,none⟩,⟨3,4,some 7⟩] := by native_decide

/-- Only the first two aligned words and the final word need source openings for this read. -/
example : SP1Clean.TraceGen.QuietWordIntervals.openings memory 5 {2} ⟨6,23⟩ =
    [⟨0,16⟩,⟨24,8⟩] := by native_decide

/-- The large sparse buffer has one opening, irrespective of its number of aligned words. -/
example : SP1Clean.TraceGen.QuietWordIntervals.openings ⟨[(65536,0x73)]⟩ (2^45) ∅ ⟨131072,8*(2^24+1)⟩ =
    [⟨131072,8*(2^24+1)⟩] := by native_decide

end SP1CleanTest.Alignment.WordIntervalReads
