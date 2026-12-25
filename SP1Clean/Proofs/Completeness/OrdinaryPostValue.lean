module

public import SP1Clean.Soundness.SyscallGrounding

/-! # The architectural word committed by an ordinary Memory push

SP1's two effect offsets determine which Sail state supplies a pushed RAM or register word.
A genuine store uses its read-modify-write theorem. A register write uses the chip's destination
effect. All immutable operands use their physically bound prior, including aliases and x0.
-/

public section

namespace SP1Clean.Soundness.RowWiring
open Channels Semantics
variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- A full post on an original instruction agrees with the architectural word at its own
micro-time and contains a canonical 64-bit field word. -/
theorem post_word {v : Trace.RowView (ZMod p)} {rf : RowFacts p} (wiring : RowWiring v rf)
    {program : GuestProgram} {source target : SailState} (effect : RowEffect program v source target)
    (pulls : MemoryPullsBound rf source) (bounds : ∀ mp ∈ rf.memPulls, Channels.MemoryMsg.isU64 mp.1)
    {m : Channels.MemoryMsg (ZMod p)} (present : m ∈ rf.memPushes) :
    Channels.MemoryMsg.isU64 m ∧
      let key := Semantics.MemoryMsg.locOf m
      let offset := match key with | .reg _ => regEffectOffset | .ram _ => ramEffectOffset
      let atPost := StateMsg.timeNat rf.statePull + offset ≤ Semantics.MemoryMsg.timeNat m
      locContent (if atPost then target else source) key = some (Word.toBitVec64 m.value) := by
  dsimp only
  rcases wiring.push_classified m present with
    ⟨mp, used, loc, word, lo, hi, noWrite⟩ |
    ⟨write, size, ⟨idx, loc, index⟩, word, time⟩ |
    ⟨read, mp, used, ⟨idx, reg⟩, loc, word, time⟩ |
    ⟨_, size, loc, zero, time⟩ |
    ⟨cell, size, loc, time, newWord⟩
  · refine ⟨?_, ?_⟩
    · change Word.isU64 m.value
      rw [word]
      exact bounds mp used
    have prior := pulls mp used
    rw [← loc, ← word] at prior
    cases kind : Semantics.MemoryMsg.locOf m with
    | reg idx => simpa only [kind, regEffectOffset, ite_eq_right (Nat.not_le.mpr hi)] using prior
    | ram cell =>
      rw [kind] at prior
      simp only
      split
      · rw [locContent_ram_congr (effect.mem.1 (noWrite cell kind)) cell]
        exact prior
      · exact prior
  · refine ⟨size, ?_⟩
    rw [loc, time, word]
    simp only [regEffectOffset, le_refl, ite_true]
    have regs := effect.regs
    rw [ite_eq_left write] at regs
    exact regs.1 idx index
  · refine ⟨?_, ?_⟩
    · change Word.isU64 m.value
      rw [word]
      exact bounds mp used
    have current := pulls mp used
    rw [← loc, reg] at current
    rw [reg, time, word]
    simp only [regEffectOffset, le_refl, ite_true, locContent]
    have regs := effect.regs
    rw [ite_eq_right (by simp [read])] at regs
    rw [regs idx]
    exact current
  · refine ⟨size, ?_⟩
    rw [loc, time, zero]
    simp [locContent, SailState.get_reg?]
  · refine ⟨size, ?_⟩
    rw [loc, time]
    simpa only [ramEffectOffset, le_refl, ite_true] using newWord effect pulls

end SP1Clean.Soundness.RowWiring
