module

public import SP1ToMathlib.MultisetWalk

/-! # Synchronizing a sparse physical walk with consecutive execution cut positions -/

@[expose] public section

namespace Multiset.Walk

/-- A strictly ordered sparse walk carries an invariant through every cut of a dense
execution. The caller advances it at the actual edge and preserves it across gaps.
It recovers the state at every dense cut as well as the incoming and terminal edge states. -/
theorem synchronize {Row State : Type*} (edge : Row → State × State) (stamp : Row → ℕ)
    (rows : List Row) {start finish : State} (walk : IsWalk edge start finish rows)
    (sorted : rows.Pairwise (fun a b => stamp a < stamp b)) (limit : ℕ) (invariant : ℕ → State → Prop)
    (initial : invariant 0 start)
    (advance : ∀ r ∈ rows, stamp r < limit → invariant (stamp r) (edge r).1 → invariant (stamp r + 1) (edge r).2)
    (preserve : ∀ k < limit, (∀ r ∈ rows, stamp r ≠ k) → ∀ state, invariant k state → invariant (k+1) state) :
    (∀ r ∈ rows, stamp r ≤ limit → invariant (stamp r) (edge r).1) ∧
      ((∀ r ∈ rows, stamp r < limit) → invariant limit finish) ∧
      ∀ n ≤ limit, ∃ state, invariant n state := by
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
  refine ⟨?_,?_,?_⟩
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

  · intro n below
    obtain ⟨state,_,holds,_⟩ := atCut n below
    exact ⟨state,holds⟩

private def foldEdges {α σ : Type*} (update : σ → α → σ) (state : σ) : List α → List (α × σ × σ)
  | [] => []
  | row :: rest => (row, state, update state row) :: foldEdges update (update state row) rest

private theorem foldEdges_spec {α σ : Type*} (update : σ → α → σ) (state : σ) (rows : List α) :
    (foldEdges update state rows).map Prod.fst = rows ∧
    IsWalk Prod.snd state (rows.foldl update state) (foldEdges update state rows) ∧
    ∀ r ∈ foldEdges update state rows, r.2.2 = update r.2.1 r.1 := by
  induction rows generalizing state with
  | nil => exact ⟨rfl,rfl,by simp [foldEdges]⟩
  | cons r rs ih =>
    obtain ⟨projected,trail,updates⟩ := ih (update state r)
    exact ⟨congrArg (List.cons r) projected,⟨rfl,trail⟩,fun _ hit => (List.mem_cons.mp hit).elim (fun same => same ▸ rfl) (updates _)⟩

/-- A sparse ordered list of semantic updates folds over a dense trace. The invariant
advances at its actual positions and is preserved at every intervening cut. -/
theorem synchronize_fold {α σ : Type*} (update : σ → α → σ) (stamp : α → ℕ) (rows : List α)
    (start : σ) (limit : ℕ) (sorted : rows.Pairwise (fun a b => stamp a < stamp b))
    (inside : ∀ r ∈ rows, stamp r < limit) (invariant : ℕ → σ → Prop) (initial : invariant 0 start)
    (advance : ∀ r ∈ rows, ∀ state, invariant (stamp r) state → invariant (stamp r+1) (update state r))
    (preserve : ∀ k < limit, (∀ r ∈ rows, stamp r ≠ k) → ∀ state, invariant k state → invariant (k+1) state) :
    invariant limit (rows.foldl update start) := by
  obtain ⟨projection,trail,steps⟩ := foldEdges_spec update start rows
  let stamps (edge : α × σ × σ) := stamp edge.1
  have order : (foldEdges update start rows).Pairwise (fun a b => stamps a < stamps b) := by
    rwa [← projection,List.pairwise_map] at sorted
  have present r (member : r ∈ foldEdges update start rows) : r.1 ∈ rows :=
    projection ▸ List.mem_map_of_mem (f := Prod.fst) member
  apply (synchronize Prod.snd stamps _ trail order limit invariant initial ?_ ?_).2.1
    (fun r m => inside _ (present r m))
  · intro r m _ prior
    rw [steps r m]
    exact advance _ (present r m) _ prior
  · intro k before absent
    apply preserve k before
    intro r m
    obtain ⟨edge,live,rfl⟩ := List.mem_map.mp (show r ∈ (foldEdges update start rows).map Prod.fst by rwa [projection])
    exact absent _ live

end Multiset.Walk
