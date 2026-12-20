module

public import SP1Clean.Export.BootSlots

/-! # Final execution controls for a packed boot claim

HALT fixes the current PC. The physical header already contains the final clock,
whose range bound and agreement with the reconstructed endpoint follow from compilation.
-/

public section

open Clean

namespace SP1Clean.Export.BootExecution
open Air.Flat Semantics Machine FormalModel

attribute [local irreducible] NativeShard.SpatialReads.Payload.assembly

/-- Decode the native clock from the two 24-bit halves of the physical header. -/
@[expose] def endpointClock (cells : Array (ZMod SP1Prime)) : Nat :=
  let input := SlotEnsemble.header SP1PublicIO (Environment.fromArray cells (.empty _))
  clkNat input.final_clk_high input.final_clk_low

private theorem compiled_pc {c : BootClaim} {hs : List Bytes} {w : OpenedWitness c}
    (made : compileOpened? c hs = some w) : Machine.haltPc = w.endpoint.registers.pc := by
  obtain ⟨suffix, ⟨t, run, obs, opening⟩, _⟩ := compileOpened?_source made
  subst hs
  have original : Shard.ReleaseStatementExecution c.limits SP1Prime c.commitments c.image
      (c.boot w.hints) t w.events := by
    obtain ⟨_, _, found, path, _⟩ := (executes_iff_run c w.hints).mp
      (w.native.sound (compileOpened?_accepted made).2)
    rw [run] at found
    cases found
    exact path
  have halted : t.realize.host.exitCode ≠ none := by
    change t.host.exitCode ≠ none
    intro eq
    have stopped := BootClaim.observes_halted obs
    rw [eq] at stopped
    contradiction
  have parked := replayEvents?_terminal_pc (fun h => (h rfl).elim) original.1.1.1.2.replay halted
  change t.sail.registers.get? .PC = some Machine.haltPc at parked
  rw [opening]
  change Machine.haltPc = (t.sail.registers.get? .PC).getD 0
  rw [parked]
  rfl

/-- The reserved HALT address and the actual cells of any successful packing
recover the two endpoint controls without an extra execution premise. -/
theorem read_controls {c : BootClaim} {caps : Vector Nat 130} {hs : List Bytes} {w : OpenedWitness c}
    (made : compileOpened? c hs = some w)
    (fit : SlotEnsemble.Fits w.rows (capacities (context c w.hints (w.endpoint.snapshot c)) caps)) :
    Machine.haltPc = w.endpoint.registers.pc ∧
      endpointClock (w.toSlots caps fit).cells.toArray = w.endpoint.clock := by
  refine ⟨compiled_pc made, ?_⟩
  obtain ⟨minimal, checked⟩ := compileOpened?_accepted made
  have accepted := (w.toSlots_iff caps fit).mpr ⟨minimal, w.native.checkRows_of_check checked⟩
  have header : SlotEnsemble.header SP1PublicIO (Environment.fromArray (w.toSlots caps fit).cells.toArray (.empty _)) =
      (context c w.hints (w.endpoint.snapshot c)).header := accepted.2.1
  have bound := (w.native.execution_of_check checked).1.1.1.boundaryBounds.2.2.2.2.1
  have binding := SP1StateBoundary.ofExecution_target (p := SP1Prime) (c.boot w.hints)
    (w.endpoint.snapshot c) c.commitments bound
  unfold endpointClock
  rw [header]
  exact SailBoundary.TargetFor.clock bound binding

end SP1Clean.Export.BootExecution
