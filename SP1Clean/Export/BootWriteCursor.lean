module

public import SP1Clean.Export.BootEditWitness
import SP1Clean.Export.BootStreamRows
public import SP1Clean.Native.Operations.ClockParts
public import SP1Clean.Native.Operations.WriteCursorBoundary
public import ToClean.Gadgets.PrefixSelection

/-! # Closing the WRITE cursor from the boot header and stream masks

The terminal row and the verifier use the same outgoing cursor. Its clock
is a linear recombination of the header fields. Three prefix selections
read the private counters, while the claim fixes the public output length.
No terminal position needs its own witness.
-/

public section

open Clean

namespace SP1Clean.Export.BootWriteCursor
open Air.Flat Circuit Gadgets Semantics Machine FormalModel BootExecution WriteEffects

/-- The header already splits the final clock at both bus boundaries. -/
@[expose] def parts {R : Type} (h : SP1PublicIO R) : ClockParts R :=
  ⟨h.final_clk_0_16, h.final_clk_16_24, h.final_clk_24_32, h.final_clk_32_48⟩

theorem eval_clock (env : Environment SP1Field) (h : Var SP1PublicIO SP1Field) :
    eval env (parts h).address = (parts (eval env h)).address := by
  simp only [parts, ClockParts.address, circuit_norm]

/-- The four checked chunks encode exactly the clock decoded from the two State limbs. -/
theorem clock_eq (h : SP1PublicIO SP1Field) (checked : ClockParts.circuit.Spec (parts h)) :
    (parts h).address = Address.ofNat (clkNat h.final_clk_high h.final_clk_low) :=
  (Address.ofNat_toNat ((parts h).address_bounded checked)).symm.trans
    (congrArg Address.ofNat ((parts h).time checked))

/-- The ordinary header bounds already discharge the clock assertion. -/
theorem clock_of_header (cells : Array SP1Field)
    (bounded : (SlotEnsemble.header SP1PublicIO (Environment.fromArray cells (.empty SP1Field))).LimbBounds) :
    (parts (SlotEnsemble.header SP1PublicIO (Environment.fromArray cells (.empty SP1Field)))).address =
      Address.ofNat (endpointClock cells) := by
  obtain ⟨_, _, _, _, _, _, _, lo, ml, mh, hi, _⟩ := bounded
  exact clock_eq (SlotEnsemble.header SP1PublicIO (Environment.fromArray cells (.empty SP1Field))) ⟨lo, ml, mh, hi⟩

variable {cap : AdviceCapacity}

/-- The outgoing clock, byte counts and number of consumed hook replies. -/
@[expose] def cursor (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field)
    (limbs : fields 3 SP1Field) : StreamCursor SP1Field :=
  ⟨limbs, PrefixMask.pick Address.ofNat x.stdout.1, PrefixMask.pick Address.ofNat x.stderr.1,
    Address.ofNat c.output.length, PrefixMask.pick Address.ofNat x.repliesUsed⟩

/-- The same five fields on the actual header and advice wires. -/
@[expose] def cursorExpr (c : BootClaim) (x : Var (Advice cap c.publicInputs.replies.length) SP1Field)
    (limbs : Var (fields 3) SP1Field) : Var StreamCursor SP1Field :=
  ⟨limbs, PrefixMask.pickExpr Address.ofNat x.stdout.1, PrefixMask.pickExpr Address.ofNat x.stderr.1,
    const (M := fields 3) (Address.ofNat c.output.length), PrefixMask.pickExpr Address.ofNat x.repliesUsed⟩

theorem eval_cursorExpr (env : Environment SP1Field) (c : BootClaim)
    (x : Var (Advice cap c.publicInputs.replies.length) SP1Field) (limbs : Var (fields 3) SP1Field) :
    eval env (cursorExpr c x limbs) = cursor c (eval env x) (eval env limbs) := by
  rw [ProvableStruct.Clean.eval_eq_eval (α := Advice cap c.publicInputs.replies.length)]
  rcases x with ⟨_, _, out, err, used, _, _, _⟩
  change _ = StreamCursor.mk (eval env limbs)
    (PrefixMask.pick Address.ofNat (eval env out).1) (PrefixMask.pick Address.ofNat (eval env err).1)
    (Address.ofNat c.output.length) (PrefixMask.pick Address.ofNat (eval env used))
  simp only [cursorExpr, circuit_norm, Vector.map_id']
  exact ⟨PrefixMask.eval_pickExpr env Address.ofNat _, PrefixMask.eval_pickExpr env Address.ofNat _,
    PrefixMask.eval_pickExpr env Address.ofNat _⟩

private theorem output_eq {n : Nat} (x : ByteBuffer.Input n SP1Field)
    (valid : (ByteBuffer.circuit (p := SP1Prime) n (by decide)).Spec x) :
    PrefixMask.pick Address.ofNat x.1 = Address.ofNat (ByteBuffer.opened x).length := by
  obtain ⟨bs, room, rfl⟩ := valid
  rw [ByteBuffer.opened_pack (by decide : 2^8 < SP1Prime) room]
  exact PrefixMask.pick_eq Address.ofNat _ room (fun i => by simp [ByteBuffer.pack])

/-- Agreement with the native terminal cursor on any checked opening. Neither the
initial hint suffix nor the register and RAM edits can change these counters. -/
theorem cursor_eq (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field)
    (valid : Advice.Valid x) (hs : List Bytes) (pc : BitVec 64) (clock : Nat)
    (es : List (MemLoc × BitVec 64)) (limbs : fields 3 SP1Field) (encoded : limbs = Address.ofNat clock) :
    cursor c x limbs = finalCursor clock (.fromEndpoints (c.boot hs).host
      (((Advice.endpoint c x).opening pc clock es).snapshot c).host) := by
  let d := Advice.endpoint c x
  have out : PrefixMask.pick Address.ofNat x.stdout.1 = Address.ofNat d.stdout.length :=
    output_eq _ valid.2.2.1
  have err : PrefixMask.pick Address.ofNat x.stderr.1 = Address.ofNat d.stderr.length :=
    output_eq _ valid.2.2.2.1
  have used : PrefixMask.pick Address.ofNat x.repliesUsed = Address.ofNat d.consumed.val :=
    PrefixMask.pick_eq_length Address.ofNat _ valid.2.2.2.2.1
  have hooks : (BootStreamRows.streams c d).hooks.length = d.consumed.val := by
    change (c.publicInputs.replies.take d.consumed.val).length = _
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt_succ d.consumed.isLt)]
  rw [cursor, encoded, out, err, used, BootStreamRows.fromEndpoints, finalCursor, hooks]
  rfl

/-- A packed submission needs only the shared advice check and the public header
equality. The terminal ticket and the final verifier pull can use this same value. -/
theorem packed_eq {c : BootClaim} {layout : Layout} (w : EditWitness c layout)
    (valid : Advice.Valid w.advice)
    (header : SlotEnsemble.header SP1PublicIO (Environment.fromArray w.cells.toArray (.empty SP1Field)) =
      bootHeader c w.cells.toArray) :
    cursor c w.advice (parts (SlotEnsemble.header SP1PublicIO
      (Environment.fromArray w.cells.toArray (.empty SP1Field)))).address =
      finalCursor w.packed.target.clock (.fromEndpoints (c.boot w.hints).host w.packed.target.host) := by
  have bounded : (SlotEnsemble.header SP1PublicIO
      (Environment.fromArray w.cells.toArray (.empty SP1Field))).LimbBounds := by
    rw [header, ← w.header_eq]
    exact SP1StateBoundary.ofExecution_limbBounds (p := SP1Prime) (c.boot w.packed.hints)
      w.packed.target c.commitments
  exact cursor_eq c w.advice valid w.hints haltPc (endpointClock w.cells.toArray)
    (BootChangeCheck.entries w.edits) _ (clock_of_header _ bounded)

end SP1Clean.Export.BootWriteCursor
