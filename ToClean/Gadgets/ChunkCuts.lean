/-
Authors: Devon Tuma
-/
module

public import ToClean.Gadgets.ByteChunks
import all ToClean.Gadgets.ByteChunks

/-! # Chunk lengths from linear expressions in the buffer masks

Clean's bounded byte strings need a way to authenticate a separate list of lengths.
`cuts_injective` recovers the lengths from the offsets of consecutive boundaries.
`weights_pack` identifies those offsets using only the two existing masks and one
extra position for the end of a full buffer. `weights_append_pack` covers a public
prefix and a private suffix in the same allocation.
-/

@[expose] public section

open Clean

namespace Gadgets.ByteChunks
open Circuit

/-- Chunk starts and the final offset, measured from an arbitrary base. -/
def cutsFrom (i : Nat) : List Nat → List Nat
  | [] => [i]
  | b :: bs => i :: cutsFrom (i + 1 + b) bs

/-- The empty tape has one boundary at zero. Each chunk adds one marker and its bytes. -/
def cuts (ns : List Nat) : List Nat := cutsFrom 0 ns

theorem cutsFrom_snoc (ns : List Nat) (i b : Nat) :
    cutsFrom i (ns ++ [b]) = cutsFrom i ns ++ [i + ns.length + ns.sum + 1 + b] := by
  induction ns generalizing i with
  | nil => simp [cutsFrom]
  | cons n ns ih =>
    simp only [List.cons_append, cutsFrom, ih, List.length_cons, List.sum_cons]
    rw [show i + 1 + n + ns.length + ns.sum + 1 + b =
      i + (ns.length + 1) + (n + ns.sum) + 1 + b by omega]

private theorem bounds {i j : Nat} {ns : List Nat} (h : j ∈ cutsFrom i ns) :
    i ≤ j ∧ j ≤ i + ns.length + ns.sum := by
  induction ns generalizing i with
  | nil =>
    simp [cutsFrom] at h
    simp [h]
  | cons n ns ih =>
    rw [cutsFrom, List.mem_cons] at h
    simp only [List.length_cons, List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

theorem le_of_mem_cuts {i : Nat} {ns : List Nat} (h : i ∈ cuts ns) :
    i ≤ ns.length + ns.sum := by
  simpa using (bounds h).2

theorem cuts_strict (ns : List Nat) : (cuts ns).Pairwise (· < ·) := by
  unfold cuts
  generalize 0 = i
  induction ns generalizing i with
  | nil => simp [cutsFrom]
  | cons n ns ih =>
    rw [cutsFrom, List.pairwise_cons]
    refine ⟨fun j hj => ?_, ih _⟩
    have := (bounds hj).1
    omega

private theorem cutsFrom_inj {i j : Nat} {xs ys : List Nat} (h : cutsFrom i xs = cutsFrom j ys) :
    i = j ∧ xs = ys := by
  induction xs generalizing i j ys with
  | nil =>
    cases ys with
    | nil => simpa [cutsFrom] using h
    | cons _ ys => cases ys <;> simp [cutsFrom] at h
  | cons b bs ih =>
    cases ys with
    | nil => cases bs <;> simp [cutsFrom] at h
    | cons c cs =>
      obtain ⟨rfl, tail⟩ := List.cons.inj h
      obtain ⟨e, rfl⟩ := ih tail
      rw [show b = c by omega]
      exact ⟨rfl, rfl⟩

theorem cuts_injective : Function.Injective cuts :=
  fun _ _ h => (cutsFrom_inj h).2

variable {m n : Nat} {R : Type}

/-- Concatenate the three columns. The first tape must be full to preserve canonical packing. -/
def append (x : Input m R) (y : Input n R) : Input (m + n) R :=
  ((x.1.1 ++ y.1.1, x.1.2 ++ y.1.2), x.2 ++ y.2)

/-- The previous slot is occupied up to and including the end offset.
Subtract the data bit at the current slot to leave only starts and the end. -/
def weights [Zero R] [One R] [Sub R] (x : Input n R) : fields (n + 1) R :=
  Vector.ofFn fun j =>
    (if j.val = 0 then 1 else ByteBuffer.read x.1.1 (j.val - 1)) - ByteBuffer.read x.2 j.val

variable {p : Nat} [Fact p.Prime]

theorem eval_append (env : Environment (F p)) (x : Var (Input m) (F p)) (y : Var (Input n) (F p)) :
    eval env (append x y) = append (eval env x) (eval env y) := by
  simp only [append, circuit_norm]

theorem eval_weights (env : Environment (F p)) (x : Var (Input n) (F p)) :
    eval env (weights x) = weights (eval env x) := by
  apply Vector.ext
  intro i hi
  by_cases h : i = 0 <;> simp [weights, circuit_norm, h, ByteBuffer.eval_read]

theorem append_pack (ys xs : List (List (BitVec 8))) :
    append (pack (p := p) (cost ys) ys) (pack n xs) = pack (cost ys + n) (ys ++ xs) := by
  unfold pack
  rw [show tokens (ys ++ xs) = tokens ys ++ tokens xs by simp [tokens], ← length_tokens ys]
  generalize tokens ys = u
  generalize tokens xs = v
  simp only [append, put, ByteBuffer.pack, Prod.mk.injEq, List.length_map, List.length_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply Vector.ext
    intro i hi
    rcases Nat.lt_or_ge i u.length with h | h
    · simp [h, show i < u.length + v.length by omega]
    · rw [Vector.getElem_append_right hi h]
      simp [show i - u.length < v.length ↔ i < u.length + v.length by omega]
  all_goals
    apply Vector.ext
    intro i hi
    rcases Nat.lt_or_ge i u.length with h | h
    · rw [Vector.getElem_append_left h]
      simp [List.getElem?_append_left h, List.getElem?_eq_getElem h, -List.map_append]
    · rw [Vector.getElem_append_right hi h]
      simp [List.getElem?_append_right h, -List.map_append]

private theorem mem_cutsFrom_iff {α : Type} (xs : List (List α)) (i j : Nat) :
    i + j ∈ cutsFrom i (xs.map List.length) ↔
      j ≤ cost xs ∧ (tokens xs)[j]?.join.isSome = false := by
  induction xs generalizing i j with
  | nil => simp [cutsFrom, cost, tokens]
  | cons b xs ih =>
    cases j with
    | zero => simp [cutsFrom, tokens]
    | succ j =>
      have size : cost (b :: xs) = b.length + 1 + cost xs := by
        simp only [cost, List.length_cons, List.map_cons, List.sum_cons]
        omega
      rw [List.map_cons, cutsFrom, List.mem_cons, or_iff_right (by omega : i + j.succ ≠ i),
        show tokens (b :: xs) = none :: (b.map some ++ tokens xs) from rfl,
        List.getElem?_cons_succ, size]
      rcases Nat.lt_or_ge j b.length with h | h
      · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map, List.getElem?_eq_getElem h]
        have miss : i + j.succ ∉ cutsFrom (i + 1 + b.length) (xs.map List.length) := by
          intro e
          have := (bounds e).1
          omega
        simp [miss]
      · rw [List.getElem?_append_right (by simpa using h), List.length_map,
          show i + j.succ = i + 1 + b.length + (j - b.length) by omega, ih]
        exact and_congr_left' (by omega)

variable {xs : List (List (BitVec 8))}

/-- The canonical tape selects each chunk boundary and nothing in the padding. -/
theorem weights_pack (room : cost xs ≤ n) :
    weights (pack (p := p) n xs) =
      Vector.ofFn fun i => if i.val ∈ cuts (xs.map List.length) then 1 else 0 := by
  apply Vector.ext
  intro j hj
  have prev : (if j = 0 then 1 else ByteBuffer.read (pack (p := p) n xs).1.1 (j - 1)) =
      if j ≤ cost xs then 1 else 0 := by
    cases j with
    | zero => simp
    | succ j =>
      have fit : j < n := by omega
      simp [pack, put, ByteBuffer.read, ByteBuffer.pack, fit, length_tokens]
  have data : ByteBuffer.read (pack (p := p) n xs).2 j =
      if (tokens xs)[j]?.join.isSome then 1 else 0 := by
    by_cases h : j < n
    · simp [pack, put, ByteBuffer.read, h]
    · have beyond : (tokens xs).length ≤ j := by rw [length_tokens]; omega
      simp [pack, put, ByteBuffer.read, h, List.getElem?_eq_none beyond]
  have cut := mem_cutsFrom_iff xs 0 j
  rw [Nat.zero_add] at cut
  simp only [weights, Vector.getElem_ofFn, prev, data, cuts, cut]
  by_cases h : j ≤ cost xs
  · cases e : (tokens xs)[j]?.join.isSome <;> simp [h]
  · have beyond : (tokens xs).length ≤ j := by rw [length_tokens]; omega
    simp [h, List.getElem?_eq_none beyond]

/-- A full public prefix and a padded private suffix share one end offset. -/
theorem weights_append_pack (ys : List (List (BitVec 8))) (room : cost xs ≤ n) :
    weights (append (pack (p := p) (cost ys) ys) (pack n xs)) =
      Vector.ofFn fun i => if i.val ∈ cuts ((ys ++ xs).map List.length) then 1 else 0 := by
  rw [append_pack]
  apply weights_pack
  simp only [cost, List.length_append, List.map_append, List.sum_append] at room ⊢
  omega

end Gadgets.ByteChunks
