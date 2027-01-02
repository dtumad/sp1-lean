module

public import SP1Clean.Soundness.TypedState
public import SP1Clean.Soundness.TypedProgram
import SP1Clean.Soundness.TimedGrounding

/-! # Typed Memory records for deterministically decoded rows

For each retained row we project the full evaluated Clean interaction list.
Pulls supply the prior records and pushes supply new or read-back records.
The ordered lists preserve repeated accesses to the same register.

Every prior record is observed at the State pull. Register operands are unchanged
until the ordinary `+4` write slot and RAM is read before its `+1` effect slot.
The family-specific row wiring proofs identify the register sources and their values.
-/

public section

open Clean

namespace SP1Clean.Soundness

open Air.Flat Circuit
open SP1Clean.Channels

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

omit [Fact (2 ^ 24 < p)] in
/-- Evaluate the canonical register-shaped Memory pull without unfolding a concrete chip input. -/
theorem eval_registerMemoryMessage (env : Environment (ZMod p))
    (clkHigh prevLow index : Expression (ZMod p)) (value : Word (Expression (ZMod p))) :
    Eval.eval env (⟨clkHigh, prevLow, index, 0, 0, value⟩ : MemoryMsg (Expression (ZMod p))) =
      (⟨Expression.eval env clkHigh, Expression.eval env prevLow, Expression.eval env index,
        0, 0, Eval.eval env value⟩ : MemoryMsg (ZMod p)) := by
  rw [ProvableStruct.Clean.eval_eq_eval]
  simp only [ProvableStruct.structEvalLiteralProc, Expression.eval]

namespace DecodedInstructionRow

/-- The active prior-memory messages consumed by this exact physical row. -/
@[expose] noncomputable def consumedMemoryMessages (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) : List (MemoryMsg (ZMod p)) :=
  consumedMessages (decoded.interactionsWith data memoryChannel)

/-- The active read-back/write messages produced by this exact physical row. -/
@[expose] noncomputable def producedMemoryMessages (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) : List (MemoryMsg (ZMod p)) :=
  producedMessages (decoded.interactionsWith data memoryChannel)

/-- The ordinary-window semantic record attached to a decoded physical row. Its bus fields are
computed from that row's actual typed interactions, while State and Program use the already-proved
canonical semantic projections of the same row. -/
@[expose] noncomputable def ordinaryRowFacts (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) : Semantics.RowFacts p :=
  let row := decoded.toChipRow data
  let readTime := Semantics.StateMsg.timeNat (statePullMessage row)
  { statePull := statePullMessage row
    statePush := statePushMessage row
    fetch := programMessageOfView row.view
    memPulls := (decoded.consumedMemoryMessages data).map fun message => (message, readTime)
    memPushes := decoded.producedMemoryMessages data }

@[simp] theorem ordinaryRowFacts_statePull (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) :
    (decoded.ordinaryRowFacts data).statePull = statePullMessage (decoded.toChipRow data) := rfl

@[simp] theorem ordinaryRowFacts_statePush (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) :
    (decoded.ordinaryRowFacts data).statePush = statePushMessage (decoded.toChipRow data) := rfl

@[simp] theorem ordinaryRowFacts_fetch (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) :
    (decoded.ordinaryRowFacts data).fetch =
      programMessageOfView (decoded.toChipRow data).view := rfl

@[simp] theorem ordinaryRowFacts_memPulls (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) :
    (decoded.ordinaryRowFacts data).memPulls =
      (decoded.consumedMemoryMessages data).map fun message =>
        (message, Semantics.StateMsg.timeNat (statePullMessage (decoded.toChipRow data))) := rfl

@[simp] theorem ordinaryRowFacts_memPushes (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) :
    (decoded.ordinaryRowFacts data).memPushes = decoded.producedMemoryMessages data := rfl

/-- The row's Memory guarantees consumed by its original Clean circuit, from the **structural** pull
currency alone — each pulled record is `isU64 ∧ ClkBound`.  This is the pre-walk (conditional) form: it
needs neither the semantic `LocalValueAt` binding nor a circuit Spec, so it discharges the monolithic
`weakSoundness` Memory-channel input *given only the assumed currency*.  That is the key to feeding the
timed grounding engine without circularity — the engine consumes `LocalStepFact`/`FrameFact`, which
assume exactly this currency, so their producer never needs the walk's own `Grounded` output. -/
theorem memoryChannelGuarantees_of_pullCurrency (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (pullCurrency : ∀ mp ∈ (decoded.ordinaryRowFacts data).memPulls,
      MemoryMsg.isU64 mp.1 ∧ MemoryMsg.ClkBound mp.1) :
    decoded.chip.table.operations.ChannelGuarantees memoryChannel.toRaw
      (decoded.environment data) := by
  apply channelGuarantees_of_consumedMessages decoded.chip.table.operations memoryChannel
    (decoded.environment data)
  intro message messageMem
  -- G1: the memory channel's `Guarantees` is the pair `isU64 ∧ ClkBound`, supplied directly by the
  -- assumed pull currency.
  change MemoryMsg.isU64 message ∧ MemoryMsg.ClkBound message
  have pairMem :
      (message, Semantics.StateMsg.timeNat (statePullMessage (decoded.toChipRow data))) ∈
        (decoded.ordinaryRowFacts data).memPulls := by
    rw [ordinaryRowFacts_memPulls]
    exact List.mem_map.mpr ⟨message, messageMem, rfl⟩
  exact pullCurrency _ pairMem

end DecodedInstructionRow

end SP1Clean.Soundness
