module

public import SP1Clean.Export.WriteCpuGrounding

/-! # Uniqueness of the physical retirement order and its cuts

Any exhaustive native grounding orders the same CPU row occurrences by strictly
increasing incoming State clock. Its event tape and every cut coincide with the
ones recovered by the memory and host resource proofs.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore HostHintReadCPU
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
  {w : EnsembleWitness (assembly image source target final)}

/-- The physical CPU tape is unique even if two grounding constructions chose different internal Memory alignments. -/
theorem carrier_order_eq (c d : GroundingCarrier (cpuBoundary w)) : c.ordered = d.ordered := by
  let clock (e : ExecutionRow SP1Prime) := StateMsg.timeNat (e.edge (cpuBoundary w).data).1
  have sorted (g : GroundingCarrier (cpuBoundary w)) : g.ordered.Pairwise (fun a b => clock a < clock b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    exact (native_carrier_clock g ⟨i,hi⟩).trans_lt
      ((g.timeline.start_lt_of_lt lt).trans_eq (native_carrier_clock g ⟨j,hj⟩).symm)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ lt gt => (lt_asymm lt gt).elim)
    (sorted c) (sorted d) (c.exhaustive.trans d.exhaustive.symm)

/-- Two exhaustive carriers on one native witness agree at the incoming clock of
every step and at the final public cut. -/
theorem carrier_cut_eq (c d : GroundingCarrier (cpuBoundary w)) {n : ℕ} (within : n ≤ c.ordered.length) :
    c.timeline.start n = d.timeline.start n := by
  have same := carrier_order_eq c d
  have size := congrArg List.length same
  by_cases before : n < c.ordered.length
  · have other : n < d.ordered.length := size ▸ before
    have row : c.ordered[n] = d.ordered[n] := List.getElem_of_eq same _
    exact (native_carrier_clock c ⟨n,before⟩).symm.trans
      ((congrArg (fun e : ExecutionRow SP1Prime => StateMsg.timeNat (e.edge (cpuBoundary w).data).1) row).trans
        (native_carrier_clock d ⟨n,other⟩))
  · have ending : n = c.rows.length := by
      have relation := c.aligned.length_eq
      simp only [List.length_map] at relation
      omega
    have ending' : n = d.rows.length := by
      have relation := d.aligned.length_eq
      simp only [List.length_map] at relation
      omega
    exact (ending ▸ c.finalClock).trans (ending' ▸ d.finalClock).symm

end SP1Clean.Export.WriteObservationAssembly
