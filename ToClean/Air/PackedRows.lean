module

public import ToClean.Air.GatedFunding

/-! # Ordered equality across independently padded rows

Clean's gated channels compare active messages up to permutation. To recover
their order, each row carries the sum of the preceding gates. This assignment
uses only field addition and keeps one physical interaction per slot. The
active rows then carry consecutive indices, even across gaps and repeated
payloads. This extends the unit balance lemmas in `Clean.Air.Balance`.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.PackedRows
open Circuit

variable {F : Type} [FiniteField F] {R : Type}

/-- The ordered payloads of the enabled rows. -/
def selected (xs : List (F × R)) : List R :=
  (xs.filter fun x => decide (x.1 = 1)).map Prod.snd

/-- Every physical gate is a bit. -/
def Binary (xs : List (F × R)) : Prop :=
  ∀ x ∈ xs, x.1 = 0 ∨ x.1 = 1

theorem selected_nil_of_off (xs : List (F × R)) (off : ∀ x ∈ xs, x.1 = 0) :
    selected xs = [] := by
  have empty : (xs.filter fun x => decide (x.1 = 1)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [off x hx]
  rw [selected, empty, List.map_nil]

theorem selected_append (xs ys : List (F × R)) :
    selected (xs ++ ys) = selected xs ++ selected ys := by
  simp only [selected, List.filter_append, List.map_append]

theorem binary_append (xs ys : List (F × R)) :
    Binary (xs ++ ys) ↔ Binary xs ∧ Binary ys := by
  simp only [Binary, List.forall_mem_append]

theorem selected_length_le (xs : List (F × R)) : (selected xs).length ≤ xs.length := by
  rw [selected, List.length_map]
  exact List.length_filter_le ..

/-- Attach the exclusive prefix sum of gates to every physical row. This
operation also works on unevaluated field expressions. -/
def ranked {A : Type} [Add A] (start : A) : List (A × R) → List (A × A × R)
  | [] => []
  | x :: xs => (x.1, start, x.2) :: ranked (start + x.1) xs

theorem ranked_length {A : Type} [Add A] (start : A) (xs : List (A × R)) :
    (ranked start xs).length = xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => simp only [ranked, List.length_cons, ih]

private theorem binary_ranked (xs : List (F × R)) :
    ∀ start : F, Binary xs → Binary (ranked start xs) := by
  induction xs with
  | nil => simp [ranked, Binary]
  | cons x xs ih =>
    intro start bits
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp bits
    rw [ranked]
    exact List.forall_mem_cons.mpr ⟨head, ih _ tail⟩

private theorem selected_ranked (xs : List (F × R)) :
    ∀ i : Nat, Binary xs → selected (ranked (i : F) xs) =
      ((selected xs).zipIdx i).map fun p => ((p.2 : F), p.1) := by
  induction xs with
  | nil => simp [ranked, selected]
  | cons x xs ih =>
    intro i bits
    obtain ⟨w, r⟩ := x
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp bits
    change w = 0 ∨ w = 1 at head
    rcases head with rfl | rfl
    · simpa [ranked, selected] using ih i tail
    · simpa [ranked, selected] using congrArg (List.cons ((i : F), r)) (ih (i+1) tail)

-- Every position has a distinct field index. The payload itself need not be unique.
private theorem eq_of_perm {xs ys : List R} (left : xs.length < ringChar F)
    (right : ys.length < ringChar F)
    (perm : (xs.zipIdx.map fun p => ((p.2 : F), p.1)).Perm
      (ys.zipIdx.map fun p => ((p.2 : F), p.1))) : xs = ys := by
  apply List.ext_getElem
  · simpa only [List.length_map, List.length_zipIdx] using perm.length_eq
  · intro i hi _
    have hit : ((i : F), xs[i]) ∈ xs.zipIdx.map (fun p => ((p.2 : F), p.1)) :=
      List.mem_map.mpr ⟨(xs[i], i),
        List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), rfl⟩
    obtain ⟨⟨r, j⟩, found, same⟩ := List.mem_map.mp (perm.mem_iff.mp hit)
    obtain ⟨hj, value⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp found)
    have idx : (j : F) = (i : F) := congrArg Prod.fst same
    have payload : r = xs[i] := congrArg Prod.snd same
    rw [Lean.Grind.IsCharP.natCast_eq_iff_of_lt _ (hj.trans right) (hi.trans left)] at idx
    subst j
    exact payload.symm.trans value.symm

variable {Row : TypeMap} [ProvableType Row] (ch : Channel F (ProvablePair field Row))

/-- Push and pull all physical rows. Only enabled rows advance the matching index. -/
def ledger (xs ys : List (F × Row F)) : List (Interaction F) :=
  (ranked 0 xs).map (fun x => ch.pushedIfValue x.1 x.2) ++
    (ranked 0 ys).map (fun y => ch.pulledIfValue y.1 y.2)

/-- Symbolic ports at fixed physical positions, including disabled rows. -/
def ports (xs ys : List (Var (ProvablePair field Row) F)) : List (AbstractInteraction F) :=
  (ranked 0 xs).map (fun x => (ch.pushedIf x.1 x.2).toRaw) ++
    (ranked 0 ys).map (fun y => (ch.pulledIf y.1 y.2).toRaw)

private theorem eval_ranked (env : Environment F) (start : Expression F)
    (xs : List (Var (ProvablePair field Row) F)) :
    (ranked start xs).map (fun x => (eval env x.1, eval env x.2.1, eval env (x.2.2 : Var Row F))) =
      ranked (eval env start) (xs.map (eval env)) := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    rw [ranked, List.map_cons, ih, List.map_cons, ranked]
    simp only [circuit_norm]

theorem eval_ports (env : Environment F) (xs ys : List (Var (ProvablePair field Row) F)) :
    (ports ch xs ys).map (AbstractInteraction.eval env) =
      ledger ch (xs.map (eval env)) (ys.map (eval env)) := by
  have ranks (zs : List (Var (ProvablePair field Row) F)) :=
    eval_ranked env 0 zs
  simp only [circuit_norm] at ranks
  rw [ports, ledger, ← ranks, ← ranks, List.map_append]
  simp only [List.map_map, Function.comp_def, Channel.eval_pushedIf, Channel.eval_pulledIf]
  simp only [circuit_norm]

theorem ledger_length (xs ys : List (F × Row F)) :
    (ledger ch xs ys).length = xs.length + ys.length := by
  simp only [ledger, List.length_append, List.length_map, ranked_length]

/-- The physical length bound protects both the channel counts and the field
indices. Balance then checks ordered equality of the two selected lists. -/
theorem ledger_iff (xs ys : List (F × Row F)) (left : Binary xs) (right : Binary ys)
    (small : xs.length + ys.length < ringChar F) :
    LogUpBalanced (ledger ch xs ys) ↔ selected xs = selected ys := by
  have bx := binary_ranked xs 0 left
  have bys := binary_ranked ys 0 right
  have gated : LogUpBalanced (ledger ch xs ys) ↔
      (selected (ranked 0 xs)).Perm (selected (ranked 0 ys)) := by
    constructor
    · intro paid
      have fit : (ledger ch xs ys).length < ringChar F := by rwa [ledger_length]
      have balanced : BalancedInteractions (ledger ch xs ys) :=
        ⟨LogUpBalanced.exists_push_of_pull fit paid,
         LogUpBalanced.activeCount_push_eq_activeCount_pull_of_isBool fit paid⟩
      exact ch.gated_perm_of_balanced (ranked 0 xs) Prod.fst Prod.snd
        (ranked 0 ys) Prod.fst Prod.snd bx bys balanced
    · exact ch.gated_logUp_of_perm (ranked 0 xs) Prod.fst Prod.snd
        (ranked 0 ys) Prod.fst Prod.snd bx bys
  have indices (zs : List (F × Row F)) (bits : Binary zs) :
      selected (ranked 0 zs) = (selected zs).zipIdx.map fun p => ((p.2 : F), p.1) := by
    simpa only [Nat.cast_zero] using selected_ranked zs 0 bits
  rw [gated, indices xs left, indices ys right]
  constructor
  · exact eq_of_perm (F := F)
      (((selected_length_le xs).trans (Nat.le_add_right _ _)).trans_lt small)
      (((selected_length_le ys).trans (Nat.le_add_left _ _)).trans_lt small)
  · intro same
    exact List.Perm.of_eq (by rw [same])

end Clean.Air.Flat.PackedRows
