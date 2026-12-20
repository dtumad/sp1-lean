module

public import SP1Clean.Export.OrdinaryRowReplay
public import SP1Clean.Export.OrdinaryMemoryPostClock
import SP1Clean.Export.OrdinaryMemoryTransfers
import SP1Clean.Proofs.Completeness.OrdinaryPostValue
import SP1Clean.Proofs.Completeness.UntouchedMemory
import SP1Clean.Semantics.Transition.OrdinaryAccessValues

/-! # Exact ordinary output records at Sail retirement

The physical push and the scheduled touch agree in all clock/address fields. Their
canonical 64-bit words both denote the Sail content at that same micro-time. Restoring
the words to the header permutation preserves duplicates and yields the full ledger.
-/

public section

open Clean

namespace SP1Clean.Export.OrdinaryMemoryTransfers
open Circuit Air.Flat Channels Semantics Soundness Machine TraceGen FormalModel.Shard
open TraceGen.OrdinaryMemory

private theorem complete_perm {α β : Type} {f : α → β} {xs ys : List α} (keys : (xs.map f).Perm (ys.map f))
    (same : ∀ x ∈ xs, ∀ y ∈ ys, f x = f y → x = y) : xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    have empty := keys.symm.eq_nil
    exact List.Perm.of_eq (List.map_eq_nil_iff.mp empty).symm
  | cons head rest ih =>
    obtain ⟨original, atRow, eqKey⟩ := List.mem_map.mp (keys.mem_iff.mp (List.mem_cons_self ..))
    cases same head List.mem_cons_self original atRow eqKey.symm
    have remove := List.perm_cons_erase atRow
    have remainder := (List.perm_cons (f head)).mp (keys.trans (remove.map f))
    exact ((ih remainder (fun x h y k => same x (List.mem_cons_of_mem _ h) y (List.mem_of_mem_erase k))).cons head).trans remove.symm

private theorem clock_roundtrip (n : ℕ) (fit : n < 2 ^ 48) :
    clkNat ((n / 2 ^ 24 : ℕ) : SP1Field) ((n % 2 ^ 24 : ℕ) : SP1Field) = n := by
  unfold clkNat
  repeat' rw [ZMod.val_natCast_of_lt (by have := Fact.out (p := 2 ^ 25 < SP1Prime); omega)]
  omega

private theorem actual_clock (r : DecodedInstructionRow SP1Prime) (data : ProverData SP1Field) (base pc : ℕ)
    (state : (r.toChipRow data).view.state = cpuStateCols base pc) (fit : base < 2 ^ 48) :
    StateMsg.timeNat (r.ordinaryRowFacts data).statePull = base := by
  change clkNat _ _ = base
  change clkNat (r.toChipRow data).view.state.clk_high
    ((r.toChipRow data).view.state.clk_0_16 + (r.toChipRow data).view.state.clk_16_24 * 65536) = base
  rw [state, cpuStateCols_clk_high, clkLow_eq, Nat.shiftRight_eq_div_pow]
  exact clock_roundtrip base fit

private theorem key_congr {m n : MemoryMsg SP1Field} (eqKey : header m = header n) :
    MemoryMsg.locOf m = MemoryMsg.locOf n ∧ MemoryMsg.timeNat m = MemoryMsg.timeNat n ∧ (m.value = n.value → m = n) := by
  cases m
  cases n
  simp only [header, Prod.mk.injEq] at eqKey
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := eqKey
  refine ⟨rfl, rfl, ?_⟩
  intro h
  dsimp only at h
  cases h
  rfl

private theorem scheduled_word {source target : SailState} {p : InstructionAccessPlan}
    (ok : p.WellFormed) (runs : p.RunsFrom (locContent source) (locContent target))
    (base : ℕ) (t : StampedTouch) (used : t.touch ∈ p) :
    let off := match t.touch.loc with | .reg _ => regEffectOffset | .ram _ => ramEffectOffset
    locContent (if base + off ≤ t.current base then target else source) t.touch.loc = some t.touch.pushed := by
  have word := (runs.ordinary_words ok used).2
  have port := ok.locKind _ used
  cases loc : t.touch.loc <;> cases slot : t.touch.slot <;>
    simp_all [AccessSlot.Accepts, StampedTouch.current, PlannedTouch.recordTime,
      AccessSlot.recordOffset, regEffectOffset, regBOffset, regCOffset, ramEffectOffset]

/-- On a genuine ordinary step every generated Memory post equals its stamped location, word
and full new clock. No word-output or physical grounding premise is part of the theorem. -/
theorem posts {image : ProgramImage} (imageValid : image.Valid)
    {source target : ExecutionState} (step : ExecutionStep (policy SP1Prime image) image.program source .ordinary target)
    (configured : SailConfigured source.sail) (loaded : RomLoaded image.program source.sail)
    (encoded : ordinaryEncodedAt image.program source.sail)
    {view : SP1TransitionView} {frontier : AccessFrontier} {result : CompiledInstructionEvent}
    (projected : projectSP1Transition? image.program ⟨source.sail, ⟨.ordinary, target.sail⟩⟩ = some view)
    (made : compileInstructionEvent? view frontier source.clock = some result) (phase : activeClockPhase source.clock)
    (clockFit : source.clock < 2 ^ 48) (canonical : ∀ t ∈ result.stamped, t.touch.loc.CanonicalAddress)
    (listed : InstructionProgram.message result.routed.id result.routed.event ∈ image.programRows)
    (valid : result.routed.id.Valid result.routed.event) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let id := result.routed.id
    let cells := (installedInstruction id).buildRow (InstalledInstructionTables.activeInput id result.routed.event) data hint
    let row : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
    (row.producedMemoryMessages data).Perm
      (result.stamped.map fun t => (MemoryHistoryAccess.ofStamped source.clock t).pushedEntry.toMemoryMsg) := by
  intro id cells row
  obtain ⟨wiring, effect, pulls⟩ := replay imageValid step configured loaded encoded projected made phase canonical listed valid data hint
  have priorPerm := priors projected made phase canonical valid data data hint
  have bounds (mp) (present : mp ∈ (row.ordinaryRowFacts data).memPulls) : Channels.MemoryMsg.isU64 mp.1 := by
    rw [DecodedInstructionRow.ordinaryRowFacts_memPulls] at present
    obtain ⟨_, member, rfl⟩ := List.mem_map.mp present
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp (priorPerm.mem_iff.mp member)
    exact Word.isU64_ofNat _
  let input := InstalledInstructionTables.activeInput id result.routed.event
  have state := (GeneratedInstructionView.of_cells id result.routed.event data cells ((installedInstruction id).rowInput_buildRow input data data hint)).1
  have start := actual_clock row data source.clock _ ((compileInstructionEvent?_coordinates made).1 ▸ state) clockFit
  have computed := compileInstructionEvent?_accessPlan_generated projected made
  have runs := ordinary_plan_values step configured loaded encoded projected computed
  apply complete_perm (f := header)
  · rw [List.map_map]
    exact post_clocks projected made phase canonical valid data data hint
  · intro actual occurs expected member eqKey
    obtain ⟨t, used, rfl⟩ := List.mem_map.mp member
    let record := (MemoryHistoryAccess.ofStamped source.clock t).pushedEntry
    obtain ⟨key, clock, ext⟩ := key_congr eqKey
    apply ext
    obtain ⟨canonicalWord, word⟩ := wiring.post_word effect pulls bounds occurs
    apply Word.eq_of_toBitVec64_eq canonicalWord (Word.isU64_ofNat _)
    have loc := entry_location record t.touch.loc rfl (canonical _ used)
    have recordFits : t.current source.clock < 2 ^ 48 := by
      have window := phase.window
      change source.clock % 2 ^ 24 + 4 < 2 ^ 24 at window
      have delta := t.touch.slot.recordOffset_le_four
      change source.clock + t.touch.slot.recordOffset < 2 ^ 48
      omega
    have stop : MemoryMsg.timeNat record.toMemoryMsg = t.current source.clock := clock_roundtrip _ recordFits
    change MemoryMsg.locOf actual = MemoryMsg.locOf record.toMemoryMsg at key
    change MemoryMsg.timeNat actual = MemoryMsg.timeNat record.toMemoryMsg at clock
    rw [key, clock, start, loc, stop] at word
    have planned : t.touch ∈ result.plan := (compileInstructionEvent?_stamped_touches made) ▸ List.mem_map_of_mem used
    have expected := scheduled_word (instructionAccessPlan_wellFormed computed) runs source.clock t planned
    change _ = Word.toBitVec64 (Word.ofNat t.touch.pushed.toNat : Word SP1Field)
    rw [Word.toBitVec64_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact Option.some.inj (word.symm.trans expected)

end SP1Clean.Export.OrdinaryMemoryTransfers
