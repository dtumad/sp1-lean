module

public import SP1Clean.Export.BootFrame
public import SP1Clean.Export.BootResourceGuard
public import SP1Clean.Export.BootSailGuard
public import SP1Clean.Export.BootStreamGuard
public import SP1Clean.Export.BootVerifier

/-! # Public checks for all four boot verifier guards

The header and advice determine the checked queue, stream, saved-PC and
resource guards. An addition by two forces a genuine advance from time one.
The body below only binds the verifier parameters. Its changed-memory pulls
are a separate ledger because padding can change the length of that list.
-/

public section

namespace SP1Clean.Export.BootGuards
open Air.Flat Circuit Gadgets Semantics Machine FormalModel BootExecution Soundness
open BootWriteCursor

/-- Public positions for the final time, saved successor and resource checks. -/
@[expose] def Checked (add : AddressSum.Inputs SP1Field → Prop) (c : BootClaim) {cap : AdviceCapacity}
    (x : Advice cap c.publicInputs.replies.length SP1Field) (h : SP1PublicIO SP1Field) : Prop :=
  BootFrame.Advanced add (parts h) ∧ h = BootFrame.expected c (parts h) ∧
  BootSailGuard.guard x = 0 ∧ BootResourceGuard.Checked add c x (parts h).address

/-- Both commitment banks, the exit code and the parked PC come from the
claim. The remaining nonconstant entries are field expressions over the
checked advice, terminal values and header. -/
@[expose] def bind (c : BootClaim) (q : Var BootQueueSeal.Counters SP1Field)
    (high low : Expression SP1Field) (last : Var OrdinaryObservation.State SP1Field)
    (stop : Var WriteEffects.StreamCursor SP1Field) : BootVerifier.Terms where
  queue := q
  queueError := .const 0
  bank d := const (M := ProvableVector Word 8)
    ((if d then c.commitments.deferred else c.commitments.committed).map fun v =>
      Semantics.bitVecToWord (p := SP1Prime) (v.setWidth 64))
  exited := .const 1
  exitCode := const (HostExitBoundary.encode c.exitCode)
  sailError := .const 0
  clockHigh := high
  clockLow := low
  pc := Vector.ofFn fun i : Fin 3 => .const ((Semantics.bitVecToWord (p := SP1Prime) haltPc)[i.val])
  execution := .const 1
  retirement := last
  cursor := stop
  streamError := .const 0
  resourceError := .const 0

/-- Evaluated arguments before the local row and header variables are bound. -/
@[expose] def values (c : BootClaim) {cap : AdviceCapacity} (x : Advice cap c.publicInputs.replies.length SP1Field)
    (h : SP1PublicIO SP1Field) (q : BootQueueSeal.Counters SP1Field) : BootVerifier.Terms :=
  bind c (BootQueueSeal.literals q) (.const h.final_clk_high) (.const h.final_clk_low)
    (const (BootSailGuard.terminal x)) (const (cursor c x (parts h).address))

variable {c : BootClaim} {l : Layout} (w : EditWitness c l)

/-- Read the public I/O header from the same cells used by the table equations. -/
abbrev header (w : EditWitness c l) :=
  SlotEnsemble.header SP1PublicIO (Environment.fromArray w.cells.toArray (.empty SP1Field))

/-- The complete native conditions that are removed when the guards are
installed. These refer to a decoded endpoint and are used only in the proof. -/
@[expose] def Valid : Prop :=
  1 < endpointClock w.cells.toArray ∧ header w = bootHeader c w.cells.toArray ∧
    SailBoundary.checkStatic (c.boot w.hints) w.packed.target = true ∧
    ResourceBoundary.checkBounds c.limits (c.boot w.hints) w.packed.target = true

theorem checked_iff (controls : w.Controls) (clock : (parts (header w)).Bounded)
    (small : c.limits.boundaryBytes < SP1Prime) {z : BootPayload.Measurements SP1Field}
    (measured : BootPayload.Measured c.limits.boundaryBytes
      ((c.boot w.hints).resources .boundaryBytes) (w.packed.target.resources .boundaryBytes) z) :
    Checked AddressSum.Spec c w.advice (header w) ↔ Valid w := by
  unfold Checked Valid
  rw [BootFrame.advanced_iff _ clock]
  refine and_congr_right fun advanced => ?_
  rw [BootFrame.expected_eq c _ clock advanced]
  refine and_congr_right fun frame => ?_
  have bounded : (header w).LimbBounds := by
    rw [frame, ← w.header_eq]
    exact SP1StateBoundary.ofExecution_limbBounds (p := SP1Prime) (c.boot w.hints)
      w.packed.target c.commitments
  exact and_congr (BootSailGuard.header_iff w controls advanced frame).symm
    (BootResourceGuard.checked_iff w controls small measured bounded)

private theorem queue_fits (controls : w.Controls)
    (space : ByteChunks.cost c.publicInputs.hints + l.advice.queue < SP1Prime) :
    (c.publicInputs.hints ++ w.hints).length < 2^48 := by
  have fit : ByteChunks.cost w.hints ≤ l.advice.queue :=
    ((Advice.valid_iff c w.advice).mp controls.2).1.1
  have : SP1Prime < 2^48 := by decide
  rw [List.length_append]
  unfold ByteChunks.cost at fit space
  omega

private theorem pc_eq : w.packed.target.pc = haltPc := by
  change ((w.packed.endpoint.registers.restore c).get? .PC).getD 0 = _
  rw [BootClaim.BootRegisters.pc_restore]
  rfl

private theorem clock_for (ok : Valid w) : ResourceBoundary.ClockFor w.packed.target (header w) := by
  rw [ok.2.1, ← w.header_eq]
  have bound := ((ResourceBoundary.checkBounds_iff ..).mp ok.2.2.2).2.2.2.2.1
  exact (SP1StateBoundary.ofExecution_target (p := SP1Prime) (c.boot w.hints)
    w.packed.target c.commitments bound).1

/-- All endpoint arguments of the original verifier agree simultaneously.
Neither a compiler invocation nor any semantic correctness premise is used. -/
theorem values_eq (controls : w.Controls) (ok : Valid w)
    (space : ByteChunks.cost c.publicInputs.hints + l.advice.queue < SP1Prime)
    (streams : BootStreamRows.publicCost c l.advice < 2^48)
    {q : BootQueueSeal.Counters SP1Field}
    (queues : q = BootQueueSeal.encode c (c.boot w.hints).host.io.hints w.packed.target.host.io.hints) :
    values c w.advice (header w) q = BootVerifier.literals c w.hints w.packed.target := by
  have saved := (BootSailGuard.header_iff w controls ok.1 ok.2.1).mp ok.2.2.1
  have bound := queue_fits w controls space
  have time := clock_for w ok
  rw [values, BootVerifier.literals, queues, time.1, time.2, pc_eq,
    BootSailGuard.execution_eq w ok.1, BootSailGuard.packed_eq w controls.2 saved,
    ite_eq_left bound, ite_eq_left ok.2.2.1, ite_eq_left ok.2.2.2,
    ite_eq_left (BootStreamGuard.boundaryOK_eq w controls streams)]
  unfold header
  rw [BootWriteCursor.packed_eq w controls.2 ok.2.1]
  rfl

end SP1Clean.Export.BootGuards
