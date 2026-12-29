/-
Authors: Devon Tuma
-/
module

public import ToClean.Gadgets.ByteChunkReads

/-! # Recovering the source tape after Clean has checked its encoding

A raw queue needs a reader that handles holes, invalid field bytes and a
leading data byte. An accepted queue has a live prefix and starts with a
marker if nonempty. Scan the occupancy flags backwards, then read only
the values and data bits following the first marker. The program has a
bounded cost on every path. Its correctness uses only the specification
of the original Clean assertion.

At capacity two the worst case is three reads even for adaptive readers.
This lower bound concerns all canonical queues of that capacity. A guest
may admit a smaller set of tapes.
-/

@[expose] public section

open Clean
namespace Gadgets.ByteChunks.Reader
open PFunctor FreeM

variable {p n : ℕ} [Fact p.Prime]

private def fillZero (v : Vector (F p) n) : Vector (F p) (n + 1) :=
  Vector.ofFn (Fin.cons 0 (fun i => v[i]))

private theorem fillZero_tail (v : Vector (F p) (n + 1)) (h : v[0] = 0) :
    fillZero (Vector.ofFn fun i : Fin n => v[i.succ]) = v := by
  apply Vector.ext
  rintro (_ | i) h'
  · simpa [fillZero] using h.symm
  · simp [fillZero]
    exact Fin.cons_succ _ _ (⟨i, by omega⟩ : Fin n)

private def full (n : Nat) : Program p (n + 1) := do
  let v ← column fun i : Fin n => (Col.value, i.succ)
  let d ← column fun i : Fin n => (Col.data, i.succ)
  pure (opened ((Vector.replicate _ 1, fillZero v), fillZero d))

private theorem full_charge (n : ℕ) : ∀ path : Path (full (p := p) n),
    Path.charge (fun _ => 1) (full n) path = 2 * n := by
  rw [full, show 2 * n = n + (n + 0) by omega]
  exact charge_bind _ _ (charge_column _) fun _ =>
    charge_bind _ _ (charge_column _) fun _ _ => rfl

private theorem first_zero (xs : List (List (BitVec 8))) :
    (pack (p := p) (n + 1) xs).1.2[0] = 0 ∧ (pack (p := p) (n + 1) xs).2[0] = 0 := by
  cases xs <;> simp [pack_eq, ByteBuffer.pack, tokens]

private theorem full_eq (hp : 2^8 < p) (xs : List (List (BitVec 8))) (h : cost xs = n + 1) :
    run (cell (pack (p := p) (n + 1) xs)) (full n) = xs := by
  let x := pack (p := p) (n + 1) xs
  have flags : Vector.replicate (n + 1) 1 = x.1.1 := by
    apply Vector.ext
    intro i hi
    simp [x, pack_eq, ByteBuffer.pack, length_tokens, h, Nat.le_of_lt_succ hi]
  have z := first_zero (p := p) (n := n) xs
  rw [full, run_bind, run_column, run_bind, run_column]
  change opened ((Vector.replicate _ 1, fillZero (Vector.ofFn fun i : Fin n => x.1.2[i.succ])),
    fillZero (Vector.ofFn fun i : Fin n => x.2[i.succ])) = xs
  rw [flags, fillZero_tail x.1.2 z.1, fillZero_tail x.2 z.2]
  exact opened_pack hp h.le

private def prefixLens (p n : ℕ) [Fact p.Prime] :
    Lens (monomial (Col × Fin n) (F p)) (monomial (Col × Fin (n+1)) (F p)) :=
  Lens.monomialMapFst (fun i => (i.1, i.2.castSucc))

/-- With a checked prefix, finding the last occupied slot determines all flags. -/
@[no_expose] def decodeChecked : (q : ℕ) → Program p q
  | 0 => pure []
  | n+1 => .liftBind (.live, Fin.last n) fun flag =>
    if flag = 1 then full n else (decodeChecked n).mapLens (prefixLens p n)

/-- This price also covers inconsistent or malicious answers. -/
theorem decodeChecked_cost (n : ℕ) :
    (decodeChecked (p := p) n).IsChargeBound (fun _ => 1) (2 * n - 1) := by
  induction n with
  | zero => rw [decodeChecked]; exact isChargeBound_pure _
  | succ n ih =>
    rw [decodeChecked, isChargeBound_liftBind_iff]
    refine ⟨by omega, fun flag => ?_⟩
    split
    · refine Path.isChargeBound_of_forall_charge_le (full (p := p) n).programProgress_of_nonempty ?_
      intro path
      rw [full_charge]
      omega
    · exact (IsChargeBound.mapLens (prefixLens p n) ((ih.add_left 1).mono (by omega)))

private theorem prefix_cell (xs : List (List (BitVec 8))) (i : Col × Fin n) :
    cell (pack (p := p) (n + 1) xs) (i.1, i.2.castSucc) = cell (pack n xs) i := by
  rcases i with ⟨c, i⟩
  cases c <;> simp [cell, pack_eq, ByteBuffer.pack]

/-- A packed input recovers the original tape including empty chunks. -/
theorem decodeChecked_pack (hp : 2^8 < p) (xs : List (List (BitVec 8))) (h : cost xs ≤ n) :
    run (cell (pack (p := p) n xs)) (decodeChecked n) = xs := by
  induction n with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp [cost] at h
  | succ n ih =>
    have flag : cell (pack (p := p) (n+1) xs) (.live, Fin.last n) =
        if n < cost xs then 1 else 0 := by simp [cell, pack_eq, ByteBuffer.pack, length_tokens]
    let a := cell (pack (p := p) (n+1) xs)
    rw [decodeChecked]
    change run a (if a (.live, Fin.last n) = 1 then full n else
      (decodeChecked n).mapLens (prefixLens p n)) = xs
    by_cases last : n < cost xs
    · rw [show a _ = 1 from flag.trans (ite_eq_left last), ite_eq_left rfl]
      exact full_eq hp xs (by omega)
    · rw [show a _ = 0 from flag.trans (ite_eq_right last), ite_eq_right zero_ne_one, run, FreeM.liftM_mapLens]
      change run (fun i : Col × Fin n => a (i.1, i.2.castSucc)) (decodeChecked n) = xs
      rw [show (fun i : Col × Fin n => a (i.1, i.2.castSucc)) = cell (pack n xs)
        from funext (prefix_cell xs)]
      exact ih (by omega)

/-- The only premise is discharged by the existing Clean queue assertion. -/
theorem decodeChecked_eq (hp : 2^8 < p) {x : Input n (F p)}
    (ok : (circuit n hp).Spec x) : run (cell x) (decodeChecked n) = opened x := by
  obtain ⟨xs, room, rfl⟩ := ok
  exact (decodeChecked_pack hp xs room).trans (opened_pack hp room).symm

/-! ## The exact budget at capacity two -/

private def five : Fin 5 → List (List (BitVec 8)) :=
  ![[], [[]], [[], []], [[0]], [[1]]]

private theorem five_fit : ∀ i, cost (five i) ≤ 2 := by decide

private theorem five_distinct : Function.Injective five := by
  have h : ∀ i j, five i = five j → i = j := by decide
  exact fun {i j} => h i j

private def bit (b : Bool) : F p := if b then 1 else 0

private def wire (i : Fin 5) (a : Col × Fin 2) : Bool :=
  match a with
  | (.live, j) => decide (i.val > j.val)
  | (.value, j) => decide (j.val = 1 ∧ i.val = 4)
  | (.data, j) => decide (j.val = 1 ∧ i.val ≥ 3)

private theorem five_binary (i : Fin 5) :
    (fun a => bit (p := p) (wire i a)) = cell (pack 2 (five i)) := by
  funext ⟨c,j⟩
  fin_cases i <;> cases c <;> fin_cases j <;>
    simp [cell, wire, bit, five, pack_eq, ByteBuffer.pack, tokens]

/-- Five canonical tapes use only binary field values. An adaptive reader
with two queries would have at most four distinct answer sequences. -/
private theorem two_slot_lower (b : ℕ) (t : Program p 2)
    (costBound : t.IsChargeBound (fun _ => 1) b)
    (correct : ∀ xs, cost xs ≤ 2 → run (cell (pack 2 xs)) t = xs) : 3 ≤ b := by
  let l : Lens (monomial (Col × Fin 2) (F p)) (monomial (Col × Fin 2) Bool) :=
    Lens.monomialMapSnd fun _ => bit
  let u := t.mapLens l
  have bound : u.IsChargeBound (fun _ => 1) b := IsChargeBound.mapLens l costBound
  have get (i) : run (wire i) u = five i := by
    unfold u
    rw [run, FreeM.liftM_mapLens]
    change run (fun a => bit (p := p) (wire i a)) t = _
    rw [five_binary]
    exact correct _ (five_fit i)
  have inj : Function.Injective (fun i => run (wire i) u) := by
    intro i j h
    exact five_distinct ((get i).symm.trans (h.trans (get j)))
  have h := size_bound wire u b (fun _ => reads_le bound _) inj
  simp only [Fintype.card_fin, Fintype.card_bool] at h
  by_contra! hb
  exact (show ¬ 5 ≤ 2 ^ 2 by decide) (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- On all valid encodings in two slots, three field reads are necessary and sufficient. -/
theorem two_slot_budget_iff (hp : 2^8 < p) (b : ℕ) :
    (∃ t : Program p 2, (∀ x, (circuit 2 hp).Spec x → run (cell x) t = opened x) ∧
      t.IsChargeBound (fun _ => 1) b) ↔ 3 ≤ b := by
  constructor
  · rintro ⟨t, correct, bound⟩
    exact two_slot_lower b t bound fun xs h =>
      (correct _ ⟨xs, h, rfl⟩).trans (opened_pack hp h)
  · intro h
    exact ⟨decodeChecked 2, fun _ => decodeChecked_eq hp, (decodeChecked_cost 2).mono h⟩

end Gadgets.ByteChunks.Reader
