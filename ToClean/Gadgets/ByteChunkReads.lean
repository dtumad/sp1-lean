/-
Authors: Devon Tuma
-/
module

public import ToClean.Gadgets.ByteChunks
public import PolyFun.PFunctor.Free.Cost.Measured
public import PolyFun.PFunctor.Lens.Monomial

/-! # Reading a packed byte queue through individual field requests

The byte queue decoder consumes a whole assignment. To charge access separately, this
module implements the same decoder as one PolyFun program at each public capacity. A
request names a column and position and returns one field. The first value can never
affect the output, even on a malformed input. The reader copies the remaining cells.
`projection_budget_iff` proves that this is optimal for exact decoding of all inputs.
`vector_budget_iff` gives the same lower bound for any injective placement in a larger
memory, with unrestricted choice of field addresses.

`size_bound` applies to any deterministic reader with a finite answer type. The reader
may choose later requests from earlier replies. Even then the number of different outputs
on a family with at most `b` reads cannot exceed the number of length-`b` answer sequences.
-/

@[expose] public section

open Clean

namespace Gadgets.ByteChunks.Reader

open PFunctor FreeM

/-! ## Deterministic reads with a fixed answer type -/

variable {I V R S : Type}

/-- Run one program with a deterministic answer for each address. -/
def run (a : I → V) (t : FreeM (monomial I V) R) : R :=
  (t.liftM (fun i => (pure (a i) : Id V))).run

/-- An injective address translation preserves the least budget for a fixed
function on all memories. A program using the larger address space can
be run on a smaller memory by answering extra queries from any one cell.
When there are no source cells the function is constant. -/
theorem reindex_budget_iff {J : Type} (e : I ↪ J) (f : (I → V) → R) (b : ℕ) :
    (∃ t : FreeM (monomial J V) R, (∀ a, run a t = f (a ∘ e)) ∧
      t.IsChargeBound (fun _ => 1) b) ↔
    ∃ t : FreeM (monomial I V) R, (∀ a, run a t = f a) ∧
      t.IsChargeBound (fun _ => 1) b := by
  constructor
  · rintro ⟨t, correct, cost⟩
    cases isEmpty_or_nonempty I with
    | inl h =>
      exact ⟨.pure (f isEmptyElim), fun a => congrArg f (Subsingleton.elim _ a),
        FreeM.isChargeBound_pure _⟩
    | inr h =>
      let g := Function.invFun e
      let l := Lens.monomialMapFst (B := V) g
      refine ⟨t.mapLens l, fun a => ?_, IsChargeBound.mapLens l cost⟩
      rw [run, FreeM.liftM_mapLens]
      change run (a ∘ g) t = _
      rw [correct, Function.comp_assoc,
        show g ∘ e = id from funext (Function.leftInverse_invFun e.injective)]
      rfl
  · rintro ⟨t, correct, cost⟩
    let l := Lens.monomialMapFst (B := V) e
    refine ⟨t.mapLens l, fun a => ?_, IsChargeBound.mapLens l cost⟩
    rw [run, FreeM.liftM_mapLens]
    exact correct _

/-- Number of requests on the path selected by the answers. -/
def reads (a : I → V) (t : FreeM (monomial I V) R) : Nat :=
  Path.charge (fun _ => 1) t (Path.ofHandler a t)

/-- Reading a sequence uses the same answer function for the continuation. -/
theorem run_bind (a : I → V) (t : FreeM (monomial I V) R)
    (k : R → FreeM (monomial I V) S) :
    run a (t >>= k) = run a (k (run a t)) := by
  simp only [run, FreeM.liftM_bind]
  rfl

/-- Exact path charges add when the continuation has a fixed charge. -/
theorem charge_bind (t : FreeM (monomial I V) R) (k : R → FreeM (monomial I V) S)
    {n m : Nat}
    (ht : ∀ p : Path t, Path.charge (fun _ => 1) t p = n)
    (hk : ∀ x (p : Path (k x)), Path.charge (fun _ => 1) (k x) p = m) :
    ∀ p : Path (t >>= k), Path.charge (fun _ => 1) (t >>= k) p = n + m :=
  fun p => (Path.charge_splitBind (c := fun _ => (1 : Nat)) t k p).trans
    (congrArg₂ Nat.add (ht _) (hk _ _))

/-- Read a vector of addresses in index order. -/
def column {n : Nat} (idx : Fin n → I) : FreeM (monomial I V) (Vector V n) :=
  Vector.ofFnM fun i => FreeM.lift (P := monomial I V) (idx i)

/-- A column read returns the answers in the specified order. -/
theorem run_column {n : Nat} (a : I → V) (idx : Fin n → I) :
    run a (column idx) = Vector.ofFn fun i => a (idx i) := by
  induction n with
  | zero => simp [column, run]
  | succ n ih =>
    unfold column at ih ⊢
    rw [Vector.ofFnM_succ, Vector.ofFn_succ, run_bind, ih, run_bind]
    rfl

/-- Every path in a column read visits exactly one field per position. -/
theorem charge_column {n : Nat} (idx : Fin n → I) :
    ∀ p : Path (column (V := V) idx), Path.charge (fun _ => 1) (column idx) p = n := by
  induction n with
  | zero =>
    rw [column, Vector.ofFnM_zero]
    exact fun _ => rfl
  | succ n ih =>
    unfold column
    rw [Vector.ofFnM_succ]
    apply charge_bind _ _ (ih _)
    rintro _ ⟨_, _⟩
    rfl

/-! ## The three source columns -/

/-- An occupied row starts a chunk when its data bit is zero. -/
inductive Col
  | live
  | value
  | data
deriving DecidableEq

/-- A program over this interface may adapt its addresses to previous field answers. -/
abbrev Program (p n : Nat) := FreeM (monomial (Col × Fin n) (F p)) (List (List (BitVec 8)))

/-- The answer is a single existing field cell in the packed source. -/
def cell {K : Type} {n : Nat} (x : Input n K) : Col × Fin n → K
  | (.live, i) => x.1.1[i]
  | (.value, i) => x.1.2[i]
  | (.data, i) => x.2[i]

/-- Address a field in Clean's encoding of a queue. The live bits come
first, followed by the byte values and then the chunk markers. -/
def address {n : Nat} : Col × Fin n → Fin (n + n + n)
  | (.live, i) => ⟨i.val, by omega⟩
  | (.value, i) => ⟨n + i.val, by omega⟩
  | (.data, i) => ⟨n + n + i.val, by omega⟩

/-- The three columns occupy disjoint intervals, with no aliasing inside a column. -/
theorem address_injective {n : Nat} : Function.Injective (address (n := n)) := by
  rintro ⟨c, i⟩ ⟨d, j⟩ eq
  have h := congrArg Fin.val eq
  cases c <;> cases d <;> simp only [address] at h <;>
    first | exact congrArg (Prod.mk _) (Fin.ext (by omega)) | omega

/-- One address is one field, on every queue including malformed ones. -/
theorem cell_eq_get {K : Type} {n : Nat} (x : Input n K) (i : Col × Fin n) :
    cell x i = (toElements (M := Input n) x)[(address i).val] := by
  change cell x i = ((x.1.1 ++ x.1.2) ++ x.2)[(address i).val]
  rcases i with ⟨col, j⟩
  cases col <;> simp only [cell, address, Fin.getElem_fin]
  · rw [Vector.getElem_append_left (show j.val < n + n by omega),
      Vector.getElem_append_left j.isLt]
  · rw [Vector.getElem_append_left (show n + j.val < n + n by omega),
      Vector.getElem_append_right (by omega) (by omega)]
    simp
  · rw [Vector.getElem_append_right (by omega) (by omega)]
    simp

variable {p : Nat} [Fact p.Prime]

/-- Copy the live and data bits and all values after the first slot. -/
def decode : (n : Nat) → Program p n
  | 0 => pure []
  | n + 1 => do
    let u ← column fun i => (Col.live, i)
    let v ← column fun i : Fin n => (Col.value, i.succ)
    let d ← column fun i => (Col.data, i)
    pure (opened ((u, Vector.ofFn (Fin.cons 0 (fun i => v[i]))), d))

theorem decode_eq {n : Nat} (x : Input n (F p)) : run (cell x) (decode n) = opened x := by
  cases n with
  | zero => exact (opened_empty x).symm
  | succ n =>
    rw [decode, run_bind, run_column, run_bind, run_column, run_bind, run_column]
    have get (v : Vector (F p) (n + 1)) : Vector.ofFn (fun i : Fin (n + 1) => v[i]) = v := by
      ext i hi
      simp
    change opened ((Vector.ofFn (fun i => x.1.1[i]),
      Vector.ofFn (Fin.cons 0 (fun i : Fin n => (Vector.ofFn fun j : Fin n => x.1.2[j.succ])[i]))),
      Vector.ofFn (fun i => x.2[i])) = _
    rw [get, get]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    exact opened_set_first x 0

/-- Every path has this charge, even when the answers are inconsistent. -/
theorem decode_charge (n : Nat) : ∀ path : Path (decode (p := p) n),
    Path.charge (fun _ => 1) (decode n) path = 3 * n - 1 := by
  cases n with
  | zero => exact fun _ => rfl
  | succ n =>
    rw [decode, show 3 * (n + 1) - 1 = (n + 1) + (n + ((n + 1) + 0)) by omega]
    exact charge_bind _ _ (charge_column _) fun _ =>
      charge_bind _ _ (charge_column _) fun _ =>
        charge_bind _ _ (charge_column _) fun _ _ => rfl

/-- The least uniform read bound for this particular decoder. -/
theorem decode_cost (n b : Nat) :
    (decode (p := p) n).IsChargeBound (fun _ => 1) b ↔ 3 * n - 1 ≤ b := by
  have progress := (decode (p := p) n).programProgress_of_nonempty
  constructor
  · intro h
    obtain ⟨path⟩ := progress.nonempty_path
    simpa only [decode_charge, zero_add] using Path.charge_le_of_isChargeBound h path
  · intro h
    refine Path.isChargeBound_of_forall_charge_le progress fun path => ?_
    rwa [decode_charge, zero_add]

/-- A measured program for the whole queue. The input view only supplies the answers. -/
def measured (p n : Nat) [Fact p.Prime] :
    MeasuredProgram (Input n (F p)) (List (List (BitVec 8))) (Unit → Nat) where
  View := Input n (F p)
  view := id
  Op := Col × Fin n
  spec _ _ := F p
  program _ := decode n
  answer := cell
  cost _ _ := 1

theorem measured_realizes (n : Nat) : (measured p n).Realizes opened :=
  fun x => (decode_eq x).symm

theorem measured_cost (n : Nat) : (measured p n).CostAtMost (fun _ => 3 * n - 1) := by
  intro v path i
  rw [Path.charge_apply]
  exact (decode_charge _ path).le

/-! ## Lower bounds for adaptive readers -/

/-- Replay the first `b` answers, with padding after termination. A reader with a longer
run on some other input need not return a result on that input. -/
private theorem replay [Nonempty V] (t : FreeM (monomial I V) R) (b : Nat) :
    ∃ f : (Fin b → V) → Option R, ∀ a : I → V, reads a t ≤ b →
      ∃ ans, f ans = some (run a t) := by
  induction t using FreeM.rec generalizing b with
  | pure x =>
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨fun _ => some x, fun _ _ => ⟨fun _ => v, rfl⟩⟩
  | liftBind i k ih =>
    cases b with
    | zero =>
      refine ⟨fun _ => none, fun a h => ?_⟩
      change 1 + reads a (k (a i)) ≤ 0 at h
      omega
    | succ b =>
      choose f hf using fun v : V => ih v b
      refine ⟨fun ans => f (ans 0) (fun j => ans j.succ), fun a h => ?_⟩
      change 1 + reads a (k (a i)) ≤ b + 1 at h
      obtain ⟨xs, eq⟩ := hf (a i) a (by omega)
      refine ⟨Fin.cons (a i) xs, ?_⟩
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact eq

/-- Distinct results require distinct padded answer sequences, even for adaptive programs.
Only the paths taken on this family have to fit the budget. -/
theorem size_bound {X : Type} [Fintype X] [Fintype V] [Nonempty V] (a : X → I → V)
    (t : FreeM (monomial I V) R) (b : Nat) (h : ∀ x, reads (a x) t ≤ b)
    (sep : Function.Injective (fun x => run (a x) t)) :
    Fintype.card X ≤ Fintype.card V ^ b := by
  obtain ⟨f, hf⟩ := replay t b
  choose ans eq using fun x => hf (a x) (h x)
  have inj : Function.Injective ans := by
    intro x y e
    exact sep (Option.some.inj ((eq x).symm.trans ((congrArg f e).trans (eq y))))
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective ans inj

theorem reads_le {t : FreeM (monomial I V) R} {b : Nat}
    (h : t.IsChargeBound (fun _ => 1) b) (a : I → V) : reads a t ≤ b := by
  simpa only [reads, zero_add] using Path.charge_le_of_isChargeBound h (Path.ofHandler a t)

/-- Reading every canonical single chunk of `m` bytes requires at least `8*m` bits
of responses in the worst case. This concerns canonical queues, irrespective of execution. -/
theorem lower_bound {bits : Nat} (width : p ≤ 2 ^ bits) (m b : Nat) {n : Nat} (t : Program p n)
    (h : t.IsChargeBound (fun _ => 1) b)
    (correct : ∀ xs : List (BitVec 8), xs.length = m → run (cell (pack n [xs])) t = [xs]) :
    8 * m ≤ bits * b := by
  let source (x : Fin m → Fin (2 ^ 8)) := List.ofFn (fun i => BitVec.ofFin (x i))
  let a := fun x => cell (pack (p := p) n [source x])
  have sep : Function.Injective (fun x => run (a x) t) := by
    intro x y e
    change run (cell (pack n [source x])) t = run (cell (pack n [source y])) t at e
    rw [correct _ (by simp [source]), correct _ (by simp [source])] at e
    have eq := List.ofFn_injective (List.cons.inj e).1
    funext i
    exact congrArg BitVec.toFin (congrFun eq i)
  have cap := size_bound a t b (fun _ => reads_le h _) sep
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at cap
  have count := cap.trans (Nat.pow_le_pow_left width b)
  rw [← pow_mul, ← pow_mul] at count
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp count

/-! ## The exact budget for raw assignments -/

/-- Every address at which changing the answer alone can change the result
must be read on the original input, even by an adaptive reader. -/
theorem sensitive_le_reads {I V R : Type} (t : FreeM (monomial I V) R)
    (a : I → V) (s : Finset I)
    (sensitive : ∀ i ∈ s, ∃ b : I → V, (∀ j, j ≠ i → b j = a j) ∧ run b t ≠ run a t) :
    s.card ≤ reads a t := by
  classical
  let xs := Path.positions t (Path.ofHandler a t)
  have sub : s ⊆ xs.toFinset := by
    intro i hi
    obtain ⟨b, agree, diff⟩ := sensitive i hi
    apply List.mem_toFinset.mpr
    by_contra missing
    apply diff
    have eq := Path.ofHandler_eq_of_agree_positions a b t
      (fun j hj => agree j (fun e => missing (e ▸ hj)))
    exact (output_ofHandler b t).symm.trans ((congrArg (output t) eq).trans (output_ofHandler a t))
  rw [reads, ← Path.length_eq_charge_one, Path.length_eq_length_trace]
  change s.card ≤ (Path.trace t (Path.ofHandler a t)).toList.length
  simpa [xs, Path.positions, TraceList.positions] using
    (Finset.card_le_card sub).trans (List.toFinset_card_le xs)

variable {n : Nat}

attribute [local instance 2000] FiniteField.instDecidableEq

private instance : Fintype Col := ⟨{.live, .value, .data}, by intro c; cases c <;> simp⟩

/-- Any adaptive program correct on raw inputs must visit all but the first
value cell on one full queue. All other answers are individually observable. -/
theorem raw_lower_bound (hp : 2^8 < p) (t : Program p (n + 1))
    (correct : ∀ x, run (cell x) t = opened x) :
    3 * (n + 1) - 1 ≤ reads (cell (pack (n + 1) [List.replicate n 0])) t := by
  let a := cell (pack (p := p) (n + 1) [List.replicate n 0])
  have old : run a t = [List.replicate n 0] :=
    (correct _).trans (opened_pack hp (by simp [cost, Nat.add_comm]))
  let s := Finset.univ.erase ((Col.value, 0) : Col × Fin (n + 1))
  have count : s.card = 3 * (n + 1) - 1 := by
    unfold s
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, show Fintype.card Col = 3 by decide]
  rw [← count]
  apply sensitive_le_reads t a
  rintro ⟨c, i⟩ hi
  let v : F p := match c with
    | .live => 0
    | .value => 1
    | .data => if i = 0 then 1 else 0
  let b := Function.update a (c, i) v
  let x : Input (n + 1) (F p) :=
    ((Vector.ofFn (fun j => b (.live, j)), Vector.ofFn (fun j => b (.value, j))),
      Vector.ofFn (fun j => b (.data, j)))
  have eq : cell x = b := by
    funext ⟨k, j⟩
    cases k <;> simp [cell, x]
  refine ⟨b, fun j ne => Function.update_of_ne ne _ _, fun same => ?_⟩
  have hit : cell x (c, i) = v := by rw [eq]; exact Function.update_self ..
  have sameOutput : opened x = [List.replicate n 0] := by rw [← correct x, eq, same, old]
  have ok := getElem_of_opened_full x sameOutput (by simp [cost, Nat.add_comm]) i
  cases c with
  | live => exact zero_ne_one (hit.symm.trans ok.1)
  | value =>
    have ne : i.val ≠ 0 := fun e => (Finset.mem_erase.mp hi).1 (Prod.ext rfl (Fin.ext e))
    have : Fact (1 < p) := ⟨Fact.out (p := p.Prime) |>.one_lt⟩
    change x.1.2[i.val] = 1 at hit
    have h := ok.2
    by_cases d : x.2[i.val] = 1 <;> simp [tokens, d, hit, ZMod.val_one, List.getElem_cons, ne] at h
  | data =>
    change x.2[i.val] = if i = 0 then 1 else 0 at hit
    have h := ok.2
    by_cases iz : i = 0
    · subst i
      simp at hit
      simp [tokens, hit] at h
    · have ne : i.val ≠ 0 := fun e => iz (Fin.ext e)
      simp [tokens, hit, iz, List.getElem_cons, ne] at h

/-- Exact recovery on every raw input is possible precisely at this budget or above. -/
theorem projection_budget_iff (hp : 2^8 < p) (n b : Nat) :
    (∃ t : Program p n, (∀ x, run (cell x) t = opened x) ∧ t.IsChargeBound (fun _ => 1) b) ↔
      3 * n - 1 ≤ b := by
  constructor
  · rintro ⟨t, correct, budget⟩
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact (raw_lower_bound hp t correct).trans (reads_le budget _)
  · intro h
    exact ⟨decode n, decode_eq, (decode_cost n b).mpr h⟩

/-- Even when every field of the enclosing vector is readable, there is no
cheaper way to recover this queue on all raw vectors at a fixed placement. -/
theorem vector_budget_iff {m : ℕ} (hp : 2 ^ 8 < p) (e : Col × Fin n ↪ Fin m) (b : ℕ) :
    (∃ t : FreeM (monomial (Fin m) (F p)) (List (List (BitVec 8))),
      (∀ v : Vector (F p) m, run (fun i : Fin m => v[i]) t =
        run (fun i => v[e i]) (decode n)) ∧ t.IsChargeBound (fun _ => 1) b) ↔
      3 * n - 1 ≤ b := by
  have eq := reindex_budget_iff e (fun a => run a (decode (p := p) n)) b
  constructor
  · rintro ⟨t, correct, cost⟩
    have h : ∀ a : Fin m → F p, run a t = run (a ∘ e) (decode n) := by
      intro a
      simpa only [Fin.getElem_fin, Vector.getElem_ofFn, Function.comp_def] using correct (Vector.ofFn a)
    obtain ⟨u, ok, bound⟩ := eq.mp ⟨t, h, cost⟩
    exact (projection_budget_iff hp n b).mp ⟨u, fun x => (ok _).trans (decode_eq x), bound⟩
  · intro hb
    obtain ⟨t, correct, cost⟩ := eq.mpr ⟨_, fun _ => rfl, (decode_cost n b).mpr hb⟩
    exact ⟨t, fun v => correct (fun i => v[i]), cost⟩

/-- A selector that can inspect its input before choosing the program admits zero reads. -/
theorem unrestricted {n : Nat} (x : Input n (F p)) :
    ∃ t : Program p n, t.IsChargeBound (fun _ => 1) 0 ∧ run (cell x) t = opened x :=
  ⟨.pure (opened x), FreeM.isChargeBound_pure _, rfl⟩

end Gadgets.ByteChunks.Reader
