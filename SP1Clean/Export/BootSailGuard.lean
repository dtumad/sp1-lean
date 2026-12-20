module

public import SP1Clean.Export.BootEditWitness
import SP1Clean.Export.BootRetirement
public import SP1Clean.Export.PrivateRamEdge
import SP1Clean.Soundness.RefreshWiring
import SP1Clean.Soundness.TypedTimeContracts

/-! # Sail retirement checks on the boot advice

After the clock advances, the parked HALT address and the header account for the
public part of the frame check. The remaining test is on the saved successor.
Its high limb must vanish. A host-only path also keeps all three low limbs zero.
The advice assertion bounds each limb, so a single sum checks the selected limbs
without cancellation. The very same flag chooses the terminal observation clock.
-/

public section

open Clean

namespace SP1Clean.Export.BootSailGuard
open Air.Flat Circuit Semantics Machine FormalModel BootExecution OrdinaryObservation

variable {cap : AdviceCapacity} {n : Nat}

/-- The scalar checked on the Sail assertion channel. -/
@[expose] def guard {R : Type} [One R] [Add R] [Sub R] [Mul R] (x : Advice cap n R) : R :=
  x.nextPC[3] + ((1 : R) - x.increment) * (x.nextPC[0] + x.nextPC[1] + x.nextPC[2])

/-- The adjacent empty and nonempty sentinels differ by exactly the increment bit. -/
@[expose] def terminal {R : Type} [Zero R] [One R] [Add R] [OfNat R 16777216]
    (x : Advice cap n R) : OrdinaryObservation.State R :=
  ⟨16777216 + x.increment, 0, x.retired, PrivateRamByte.addressDigits x.nextPC, 1⟩

theorem eval_guard (env : Environment SP1Field) (x : Var (Advice cap n) SP1Field) :
    eval env (guard x) = guard (eval env x) := by
  rw [ProvableStruct.Clean.eval_eq_eval (α := Advice cap n)]
  rcases x with ⟨_, _, _, _, _, pc, _, flag⟩
  change _ = (eval env pc)[3] + ((1 : SP1Field) - eval env flag) *
    ((eval env pc)[0] + (eval env pc)[1] + (eval env pc)[2])
  simp only [guard, circuit_norm]

theorem eval_terminal (env : Environment SP1Field) (x : Var (Advice cap n) SP1Field) :
    eval env (terminal x) = terminal (eval env x) := by
  rw [ProvableStruct.Clean.eval_eq_eval (α := Advice cap n)]
  rcases x with ⟨_, _, _, _, _, pc, count, flag⟩
  change _ = OrdinaryObservation.State.mk (16777216 + eval env flag) 0 (eval env count)
    (PrivateRamByte.addressDigits (eval env pc)) 1
  simp only [terminal, PrivateRamByte.eval_addressDigits, circuit_norm]

private theorem high_iff (v : Word SP1Field) (small : v.isU64) :
    v[3] = 0 ↔ v.toBitVec64.toNat < 2^48 := by
  obtain ⟨lo, mid, hi, _⟩ := Word.lt_cases_of_isU64 small
  rw [← ZMod.val_eq_zero, Word.toBitVec64_toNat small, Word.toNat_def]
  omega

private theorem sum_iff (v : Word SP1Field) (small : v.isU64) :
    v[3] + (v[0] + v[1] + v[2]) = 0 ↔ v.toBitVec64 = 0 := by
  obtain ⟨a, b, d, e⟩ := Word.lt_cases_of_isU64 small
  have room : v[3].val + (v[0].val + v[1].val + v[2].val) < SP1Prime := by
    have : 2^18 < SP1Prime := by decide
    omega
  have cast : ((v[3].val + (v[0].val + v[1].val + v[2].val) : Nat) : SP1Field) =
      v[3] + (v[0] + v[1] + v[2]) := by simp
  rw [← cast, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt room, ← BitVec.toNat_inj,
    Word.toBitVec64_toNat small, Word.toNat_def, show (0 : BitVec 64).toNat = 0 from rfl]
  omega

/-- Only canonical advice is needed to interpret the sum as a saved-PC test. -/
theorem guard_iff (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field)
    (valid : Advice.Valid x) :
    guard x = 0 ↔ (Advice.endpoint c x).nextPC.toNat < 2^48 ∧
      ((Advice.endpoint c x).increment = false → (Advice.endpoint c x).nextPC = 0) := by
  have small : x.nextPC.isU64 := valid.2.2.2.2.2.1
  have bit : x.increment = if (Advice.endpoint c x).increment then 1 else 0 :=
    congrArg Advice.increment ((Advice.valid_iff c x).mp valid).2
  cases flag : (Advice.endpoint c x).increment with
  | false =>
    have off : x.increment = 0 := by simpa [flag] using bit
    rw [guard, off, sub_zero, one_mul, sum_iff _ small]
    constructor
    · intro saved
      have zero : (Advice.endpoint c x).nextPC = 0 := saved
      exact ⟨by rw [zero]; decide, fun _ => zero⟩
    · exact fun h => h.2 rfl
  | true =>
    have on : x.increment = 1 := by simpa [flag] using bit
    rw [guard, on, sub_self, zero_mul, add_zero, high_iff _ small]
    exact ⟨fun bound => ⟨bound, fun h => Bool.noConfusion h⟩, fun h => h.1⟩

variable {c : BootClaim} {layout : Layout} (w : EditWitness c layout)

/-- Keep the decoded clock bound when working before header validation. -/
theorem packed_iff (controls : w.Controls) (advanced : 1 < endpointClock w.cells.toArray) :
    SailBoundary.checkStatic (c.boot w.hints) w.packed.target = true ↔
      endpointClock w.cells.toArray < 2^48 ∧ guard w.advice = 0 := by
  refine (BootRetirement.boot_static w.hints w.endpoint haltPc (endpointClock w.cells.toArray)
    (BootChangeCheck.entries w.edits) advanced).trans ?_
  rw [guard_iff c w.advice controls.2]
  exact and_congr Iff.rfl (and_iff_right (by decide : haltPc.toNat < 2^48))

/-- The actual public header already supplies the entire remaining clock bound. -/
theorem header_iff (controls : w.Controls) (advanced : 1 < endpointClock w.cells.toArray)
    (header : SlotEnsemble.header SP1PublicIO (Environment.fromArray w.cells.toArray (.empty SP1Field)) =
      bootHeader c w.cells.toArray) :
    SailBoundary.checkStatic (c.boot w.hints) w.packed.target = true ↔ guard w.advice = 0 := by
  have bounded : (SlotEnsemble.header SP1PublicIO
      (Environment.fromArray w.cells.toArray (.empty SP1Field))).LimbBounds := by
    rw [header, ← w.header_eq]
    exact SP1StateBoundary.ofExecution_limbBounds (p := SP1Prime) (c.boot w.packed.hints)
      w.packed.target c.commitments
  obtain ⟨hi, lo, _⟩ := Soundness.finalBoundaryStateMessage_bounds _ bounded
  exact (packed_iff w controls advanced).trans (and_iff_right (Soundness.clkNat_lt_of_limbs hi lo))

/-- The execution bit is fixed even when the trace contains only a HALT. -/
theorem execution_eq (advanced : 1 < endpointClock w.cells.toArray) :
    SailBoundary.executionShardFlag (F := SP1Field) (c.boot w.hints) w.packed.target = 1 :=
  ite_eq_right (show (c.boot w.hints).clock ≠ w.packed.target.clock from Nat.ne_of_lt advanced)

/-- Compute the native terminal pull directly from the three advice controls. -/
theorem packed_eq (valid : Advice.Valid w.advice) (checked : guard w.advice = 0) :
    terminal w.advice = finalFor (p := SP1Prime) (c.boot w.hints).sail w.packed.target.sail := by
  have saved := ((guard_iff c w.advice valid).mp checked).2
  have packed := ((Advice.valid_iff c w.advice).mp valid).2
  have bit : w.advice.increment = if w.endpoint.increment then 1 else 0 :=
    congrArg Advice.increment packed
  have sentinel : (16777216 : SP1Field) + w.advice.increment =
      (if w.endpoint.increment then Mode.nonempty else Mode.empty).sentinel := by
    rw [bit]
    cases w.endpoint.increment <;> decide
  refine Eq.trans ?_ (BootRetirement.boot_finalFor (p := SP1Prime) w.hints w.endpoint haltPc
    (endpointClock w.cells.toArray) (BootChangeCheck.entries w.edits) saved).symm
  rw [terminal, sentinel, congrArg Advice.retired packed, congrArg Advice.nextPC packed]
  rfl

end SP1Clean.Export.BootSailGuard
