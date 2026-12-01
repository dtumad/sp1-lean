import SP1Clean.Export.OrdinaryMemoryTransfers
import SP1Clean.Proofs.Completeness.GeneratedInstructionEffect
import SP1Clean.Semantics.Transition.OrdinaryAccessValues

/-! # The genuine instruction row recovers the Sail successor

The compiled prior permutation authenticates every Memory word read by the original
registered chip. The complete native address encoding and the sequential execution of
its access plan therefore supply the incoming register and byte-addressed RAM contents.
-/

namespace SP1Clean.Export.OrdinaryMemoryTransfers

open Circuit Air.Flat Channels Semantics Soundness Soundness.Target Machine TraceGen FormalModel.Shard
open TraceGen.OrdinaryMemory
private abbrev F := ZMod SP1Prime
private abbrev installed := ProtectedOrdinaryReceipt.component (p := SP1Prime)

/-- Encoding a legal tagged register or aligned RAM cell as a Memory message decodes back
to its original location. This includes RAM above the first 32 address slots. -/
theorem entry_location (e : MemRecordEntry) (loc : MemLoc) (key : e.addr = loc.busAddress) (legal : loc.CanonicalAddress) :
    MemoryMsg.locOf (e.toMemoryMsg (p := SP1Prime)) = loc := by
  let m := e.toMemoryMsg (p := SP1Prime)
  have address : m.addr0.val + m.addr1.val * 2 ^ 16 + m.addr2.val * 2 ^ 32 = e.addr := by
    change Address.toNat (Address.ofNat (p := SP1Prime) e.addr) = _
    exact Address.toNat_ofNat _ (key ▸ MemLoc.busAddress_lt_two_pow_48 legal)
  cases loc with
  | reg idx =>
    apply MemoryMsg.locOf_register
    all_goals simp only [MemRecordEntry.toMemoryMsg, key, MemLoc.busAddress,
      Nat.mod_eq_of_lt (by have := idx.isLt; omega : idx.toNat < 2 ^ 16),
      Nat.div_eq_of_lt (by have := idx.isLt; omega : idx.toNat < 2 ^ 16),
      Nat.div_eq_of_lt (by have := idx.isLt; omega : idx.toNat < 2 ^ 32), Nat.zero_mod, Nat.cast_zero]
  | ram cell =>
    change 32 ≤ cell.toNat * 8 ∧ cell.toNat * 8 < 2 ^ 48 at legal
    change e.addr = cell.toNat * 8 at key
    have different : ¬ (m.addr0.val < 32 ∧ m.addr1 = 0 ∧ m.addr2 = 0) := by
      rintro ⟨small, middle, high⟩
      rw [middle, high] at address
      simp only [ZMod.val_zero, zero_mul, add_zero] at address
      omega
    change (if _ then _ else _) = MemLoc.ram cell
    rw [ite_eq_right different, address, key]
    simp only [Nat.mul_div_cancel _ (by decide : 0 < 8), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The physical incoming Memory currency obtained directly from a generated ordinary row. -/
theorem pulls_source {program : GuestProgram} {located : LocatedTransition} {view : SP1TransitionView}
    {frontier : AccessFrontier} {base : ℕ} {result : CompiledInstructionEvent}
    (projected : projectSP1Transition? program located = some view)
    (made : compileInstructionEvent? view frontier base = some result) (phase : activeClockPhase base)
    (canonical : ∀ t ∈ result.stamped, t.touch.loc.CanonicalAddress)
    (valid : result.routed.id.Valid result.routed.event)
    (runs : result.plan.RunsFrom (locContent located.source) (locContent located.transition.target))
    (data evaluation : ProverData F) (hint : ProverHint F) :
    let id := result.routed.id
    let cells := (installed id).buildRow (InstalledInstructionTables.activeInput id result.routed.event) data hint
    let row : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
    MemoryPullsBound (row.ordinaryRowFacts evaluation) located.source := by
  intro id cells row pair member
  rw [DecodedInstructionRow.ordinaryRowFacts_memPulls] at member
  obtain ⟨message, occurs, rfl⟩ := List.mem_map.mp member
  obtain ⟨t, used, rfl⟩ := List.mem_map.mp ((priors projected made phase canonical valid data evaluation hint).mem_iff.mp occurs)
  have plan := compileInstructionEvent?_accessPlan_generated projected made
  have member : t.touch ∈ result.plan := (compileInstructionEvent?_stamped_touches made) ▸ List.mem_map_of_mem used
  have source := (runs.ordinary_words (instructionAccessPlan_wellFormed plan) member).1
  change locContent located.source (MemoryMsg.locOf (operandPredecessor t).toMemoryMsg) =
    some (Word.toBitVec64 (wordOfNat t.touch.pulled.toNat : Word F))
  rw [entry_location _ t.touch.loc rfl (canonical _ used), toBitVec64_wordOfNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact source

end SP1Clean.Export.OrdinaryMemoryTransfers
