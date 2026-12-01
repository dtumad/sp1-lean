module

public import SP1Clean.Semantics.Transition.AccessPlan

/-! # Architectural values at ordinary Memory transfer slots

Within one instruction only the RAM word at +1 and the A register at +4 can change
value. Every earlier alias at a register is consequently a read-back of the incoming
word, and every effect-slot transfer is the final transfer at that location.
-/

@[expose] public section

namespace SP1Clean.Semantics.InstructionAccessPlan

private theorem earlier_alias {a b : PlannedTouch} {p : InstructionAccessPlan}
    (ok : WellFormed (a :: p)) (later : b ∈ p) (same : a.loc = b.loc) :
    a.slot = .opC ∨ a.slot = .opB := by
  have time := (List.pairwise_cons.mp ok.ordered).1 b later
  have left := ok.locKind a List.mem_cons_self
  have right := ok.tail.locKind b later
  rw [same] at left
  cases aSlot : a.slot <;> cases bSlot : b.slot <;> cases key : b.loc <;>
    simp_all [AccessSlot.Accepts, AccessSlot.recordOffset]
  exact (by decide : ¬ regEffectOffset < regBOffset) time

private theorem frame_at {p : InstructionAccessPlan} {initial final : LocationValues} {key : MemLoc}
    (runs : RunsFrom p initial final) (absent : ∀ t ∈ p, key ≠ t.loc) : final key = initial key := by
  induction p generalizing initial with
  | nil => rw [runsFrom_nil_iff.mp runs]
  | cons t p ih =>
    obtain ⟨_, tail⟩ := runsFrom_cons_iff.mp runs
    rw [ih tail (fun x h => absent x (List.mem_cons_of_mem _ h)),
      Function.update_of_ne (absent t List.mem_cons_self)]

/-- Full chronological execution identifies the physical source word at every slot and the
architectural target word at every RAM/A slot, even when multiple roles alias a register. -/
theorem RunsFrom.ordinary_words {p : InstructionAccessPlan} {initial final : LocationValues}
    (runs : RunsFrom p initial final) (ok : WellFormed p) {t : PlannedTouch} (used : t ∈ p) :
    initial t.loc = some t.pulled ∧
      (if t.slot = .opC ∨ t.slot = .opB then initial else final) t.loc = some t.pushed := by
  induction p generalizing initial with
  | nil => contradiction
  | cons a p ih =>
    obtain ⟨head, tail⟩ := runsFrom_cons_iff.mp runs
    rcases List.mem_cons.mp used with rfl | later
    · refine ⟨head, ?_⟩
      split
      · rename_i read
        rw [ok.readback _ List.mem_cons_self read]
        exact head
      · rename_i writes
        have fixed := frame_at tail (fun next h eq => writes (earlier_alias ok h eq))
        exact fixed.trans (Function.update_self ..)
    · obtain ⟨prior, post⟩ := ih tail ok.tail later
      have same : Function.update initial a.loc (some a.pushed) t.loc = initial t.loc := by
        by_cases equalKey : t.loc = a.loc
        · rw [equalKey, Function.update_self, ok.readback _ List.mem_cons_self (earlier_alias ok later equalKey.symm), head]
        · exact Function.update_of_ne equalKey ..
      refine ⟨same ▸ prior, ?_⟩
      by_cases read : t.slot = .opC ∨ t.slot = .opB
      · simpa only [ite_eq_left read, same] using post
      · simpa only [ite_eq_right read] using post

end SP1Clean.Semantics.InstructionAccessPlan
