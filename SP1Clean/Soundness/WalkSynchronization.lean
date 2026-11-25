import SP1Clean.Soundness.Walk

/-! # Synchronizing a sparse physical walk with consecutive execution cut positions -/

namespace SP1Clean.Soundness.Walk

/-- A strictly ordered sparse walk carries an invariant through every cut of a dense
execution. The caller advances it at the actual edge and preserves it across gaps.
Both incoming edge states and the terminal state are obtained, including an empty walk. -/
theorem synchronize {Row State : Type*} (edge : Row → State × State) (stamp : Row → ℕ)
    (rows : List Row) {start finish : State} (walk : IsWalk edge start finish rows)
    (sorted : rows.Pairwise (fun a b => stamp a < stamp b)) (limit : ℕ) (invariant : ℕ → State → Prop)
    (initial : invariant 0 start)
    (advance : ∀ r ∈ rows, stamp r < limit → invariant (stamp r) (edge r).1 → invariant (stamp r + 1) (edge r).2)
    (preserve : ∀ k < limit, (∀ r ∈ rows, stamp r ≠ k) → ∀ state, invariant k state → invariant (k+1) state) :
    (∀ r ∈ rows, stamp r ≤ limit → invariant (stamp r) (edge r).1) ∧
      ((∀ r ∈ rows, stamp r < limit) → invariant limit finish) := by
  have atCut (n : ℕ) (within : n ≤ limit) : ∃ state rest, invariant n state ∧ IsWalk edge state finish rest ∧
      rest.Pairwise (fun a b => stamp a < stamp b) ∧ (∀ r, r ∈ rest ↔ r ∈ rows ∧ n ≤ stamp r) := by
    induction n with
    | zero => exact ⟨start,rows,initial,walk,sorted,by simp⟩
    | succ n ih =>
      obtain ⟨state,rest,prev,trail,order,members⟩ := ih (by omega)
      have live : n < limit := within
      cases rest with
      | nil =>
        have noHit (r) (m : r ∈ rows) : stamp r ≠ n :=
          fun same => List.not_mem_nil ((members r).mpr ⟨m,same.ge⟩)
        refine ⟨state,[],preserve n live noHit state prev,trail,order,?_⟩
        intro r
        exact ⟨fun impossible => (List.not_mem_nil impossible).elim,
          fun ⟨m,late⟩ => (members r).mpr ⟨m,Nat.le_of_succ_le late⟩⟩
      | cons r tail =>
        have here := (members r).mp List.mem_cons_self
        obtain ⟨first,later⟩ := List.pairwise_cons.mp order
        by_cases now : stamp r = n
        · obtain ⟨before,next⟩ := trail
          refine ⟨(edge r).2,tail,?_,next,later,?_⟩
          · rw [← now] at prev live ⊢
            exact advance r here.1 live (before ▸ prev)
          · intro a
            constructor
            · intro m
              exact ⟨((members a).mp (List.mem_cons_of_mem _ m)).1,now ▸ first a m⟩
            · intro ⟨m,late⟩
              rcases List.mem_cons.mp ((members a).mpr ⟨m,Nat.le_of_succ_le late⟩) with eq | mt
              · subst a; omega
              · exact mt
        · have noHit (a) (m : a ∈ rows) (same : stamp a = n) : False := by
            rcases List.mem_cons.mp ((members a).mpr ⟨m,same.ge⟩) with eq | mt
            · exact now (eq ▸ same)
            · have later := first a mt; omega
          refine ⟨state,r::tail,preserve n live noHit state prev,trail,order,?_⟩
          intro a
          rw [members]
          exact and_congr_right fun m => ⟨fun le => Nat.lt_of_le_of_ne le (Ne.symm (noHit a m)),Nat.le_of_succ_le⟩
  constructor
  · intro r m within
    obtain ⟨state,rest,atState,walkRest,order,members⟩ := atCut (stamp r) within
    have live := (members r).mpr ⟨m,le_rfl⟩
    cases rest with
    | nil => exact (List.not_mem_nil live).elim
    | cons a tail =>
      rcases List.mem_cons.mp live with rfl | mt
      · exact walkRest.1 ▸ atState
      · have early := (List.pairwise_cons.mp order).1 r mt
        have late := ((members a).mp List.mem_cons_self).2
        omega
  · intro gone
    obtain ⟨state,rest,atState,trail,_,members⟩ := atCut limit le_rfl
    cases rest with
    | nil => exact trail ▸ atState
    | cons a tail =>
      obtain ⟨m,late⟩ := (members a).mp List.mem_cons_self
      exact (Nat.not_lt_of_ge late (gone a m)).elim

end SP1Clean.Soundness.Walk
