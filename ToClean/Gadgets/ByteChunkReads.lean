/-
Authors: Devon Tuma
-/
module

public import ToClean.Gadgets.ByteChunks
public import ToClean.Gadgets.ReadCodes
public import PolyFun.PFunctor.Free.Cost.Measured
public import PolyFun.PFunctor.Lens.Monomial

/-! # Reading a packed byte queue through individual field requests

The byte queue decoder consumes a whole assignment. To charge access separately, this
module implements the same decoder as one PolyFun program at each public capacity. A
request names a column and position and returns one field. The first value can never
affect the output, even on a malformed input. The reader copies the remaining cells.
`projection_budget_iff` proves that this is optimal for exact decoding of all inputs.
`vector_budget_iff` gives the same lower bound for any injective placement in a larger
memory, with unrestricted choice of field addresses. On canonical queues the first data bit
is already known. `decodeFixed` omits this request while keeping the address list independent
of the answers.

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

/-- An injective placement preserves the least budget on any specified set of memories.
The specification can constrain only the source cells. We can therefore answer queries
outside the placement by copying one source cell. With no cells the result is constant. -/
theorem reindex_budget_iff {J : Type} (e : I ↪ J) (f : (I → V) → R)
    (valid : (I → V) → Prop) (b : ℕ) :
    (∃ t : FreeM (monomial J V) R, (∀ a, valid (a ∘ e) → run a t = f (a ∘ e)) ∧
      t.IsChargeBound (fun _ => 1) b) ↔
    ∃ t : FreeM (monomial I V) R, (∀ a, valid a → run a t = f a) ∧
      t.IsChargeBound (fun _ => 1) b := by
  constructor
  · rintro ⟨t, correct, cost⟩
    cases isEmpty_or_nonempty I with
    | inl h =>
      exact ⟨.pure (f isEmptyElim), fun a _ => congrArg f (Subsingleton.elim _ a),
        FreeM.isChargeBound_pure _⟩
    | inr h =>
      let g := Function.invFun e
      let l := Lens.monomialMapFst (B := V) g
      refine ⟨t.mapLens l, fun a ha => ?_, IsChargeBound.mapLens l cost⟩
      rw [run, FreeM.liftM_mapLens]
      change run (a ∘ g) t = _
      have eq : (a ∘ g) ∘ e = a := by
        rw [Function.comp_assoc,
          show g ∘ e = id from funext (Function.leftInverse_invFun e.injective)]
        rfl
      exact (correct _ (eq.symm ▸ ha)).trans (congrArg f eq)
  · rintro ⟨t, correct, cost⟩
    let l := Lens.monomialMapFst (B := V) e
    refine ⟨t.mapLens l, fun a ha => ?_, IsChargeBound.mapLens l cost⟩
    rw [run, FreeM.liftM_mapLens]
    exact correct _ ha

/-- The same budget equivalence for an enclosing field vector. -/
theorem vector_reindex_budget_iff {m : ℕ} (e : I ↪ Fin m) (f : (I → V) → R)
    (valid : (I → V) → Prop) (b : ℕ) :
    (∃ t : FreeM (monomial (Fin m) V) R,
      (∀ v : Vector V m, valid (fun i => v[e i]) →
        run (fun i : Fin m => v[i]) t = f (fun i => v[e i])) ∧
      t.IsChargeBound (fun _ => 1) b) ↔
    ∃ t : FreeM (monomial I V) R, (∀ a, valid a → run a t = f a) ∧
      t.IsChargeBound (fun _ => 1) b := by
  rw [← reindex_budget_iff e]
  constructor
  · rintro ⟨t, correct, cost⟩
    refine ⟨t, fun a => ?_, cost⟩
    simpa only [Fin.getElem_fin, Vector.getElem_ofFn, Function.comp_def] using
      correct (Vector.ofFn a)
  · rintro ⟨t, correct, cost⟩
    exact ⟨t, fun v => correct (fun i => v[i]), cost⟩

/-- Number of requests on the path selected by the answers. -/
def reads (a : I → V) (t : FreeM (monomial I V) R) : Nat :=
  Path.charge (fun _ => 1) t (Path.ofHandler a t)

/-- Reading a sequence uses the same answer function for the continuation. -/
theorem run_bind (a : I → V) (t : FreeM (monomial I V) R)
    (k : R → FreeM (monomial I V) S) :
    run a (t >>= k) = run a (k (run a t)) := by
  simp only [run, FreeM.liftM_bind]
  rfl

/-- An address list counts each request, including repetitions. -/
theorem positions_length (t : FreeM (monomial I V) R) (path : Path t) :
    (Path.positions t path).length = Path.charge (fun _ => 1) t path := by
  rw [← Path.length_eq_charge_one, Path.length_eq_length_trace]
  exact TraceList.length_positions _

private theorem positions_bind (t : FreeM (monomial I V) R)
    (k : R → FreeM (monomial I V) S) {xs ys : List I}
    (ht : ∀ p, Path.positions t p = xs) (hk : ∀ x p, Path.positions (k x) p = ys) :
    ∀ p : Path (t >>= k), Path.positions (t >>= k) p = xs ++ ys := by
  have split (r : FreeM (monomial I V) R) (q : Path (r >>= k)) :
      Path.positions (r >>= k) q =
        Path.positions r (Path.splitBind r k q).1 ++ Path.positions _ (Path.splitBind r k q).2 := by
    induction r using FreeM.rec with
    | pure => rfl
    | liftBind a _ ih =>
      rcases q with ⟨v, q⟩
      exact congrArg (List.cons a) (ih v q)
  intro p
  rw [split, ht, hk]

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

/-- A column visits its addresses in index order on every path. -/
theorem positions_column {m : ℕ} (idx : Fin m → I) :
    ∀ path : Path (column (V := V) idx), Path.positions (column idx) path = List.ofFn idx := by
  induction m with
  | zero =>
    rw [column, Vector.ofFnM_zero, List.ofFn_zero]
    exact fun _ => rfl
  | succ m ih =>
    unfold column at ih ⊢
    rw [Vector.ofFnM_succ, List.ofFn_succ_last]
    apply positions_bind _ _ (ih _)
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

private def restoreHead {K : Type} [Zero K] {n : ℕ} (v : Vector K n) : Vector K (n + 1) :=
  Vector.ofFn (Fin.cons 0 (fun i => v[i]))

-- All live bits and the tail of the value column are common to both readers.
-- Only the raw decoder also needs the first data bit.
private def columns {n m : ℕ} (idx : Fin m → Fin (n + 1))
    (data : Vector (F p) m → Vector (F p) (n + 1)) : Program p (n + 1) := do
  let u ← column fun i => (Col.live, i)
  let v ← column fun i : Fin n => (Col.value, i.succ)
  let d ← column fun i => (Col.data, idx i)
  pure (opened ((u, restoreHead v), data d))

/-- Copy the live and data bits and all values after the first slot. -/
@[no_expose] def decode : (n : Nat) → Program p n
  | 0 => pure []
  | _ + 1 => columns id id

/-- Read every live flag and all values and data bits after the initial marker. -/
@[no_expose] def decodeFixed : (n : Nat) → Program p n
  | 0 => pure []
  | _ + 1 => columns Fin.succ restoreHead

private theorem getColumn {K : Type} {n : ℕ} (v : Vector K n) :
    Vector.ofFn (fun i : Fin n => v[i]) = v := by
  ext i hi
  simp

private theorem run_columns {n m : ℕ} (x : Input (n + 1) (F p)) (idx : Fin m → Fin (n + 1))
    (data : Vector (F p) m → Vector (F p) (n + 1))
    (ok : data (Vector.ofFn fun i => x.2[idx i]) = x.2) :
    run (cell x) (columns idx data) = opened x := by
  rw [columns, run_bind, run_column, run_bind, run_column, run_bind, run_column]
  change opened ((Vector.ofFn (fun i => x.1.1[i]),
    restoreHead (Vector.ofFn fun i : Fin n => x.1.2[i.succ])),
    data (Vector.ofFn fun i => x.2[idx i])) = _
  rw [getColumn, ok]
  simp only [restoreHead, Fin.getElem_fin, Vector.getElem_ofFn]
  exact opened_set_first x 0

theorem decode_eq {n : Nat} (x : Input n (F p)) : run (cell x) (decode n) = opened x := by
  cases n with
  | zero => exact (opened_empty x).symm
  | succ n => exact run_columns x id id (getColumn x.2)

theorem decodeFixed_eq {n : ℕ} (hp : 2^8 < p) {x : Input n (F p)}
    (ok : (circuit n hp).Spec x) : run (cell x) (decodeFixed n) = opened x := by
  cases n with
  | zero => exact (opened_empty x).symm
  | succ n =>
    apply run_columns x Fin.succ restoreHead
    apply Vector.ext
    rintro (_ | i) h
    · have head : x.2[0] = 0 := by
        obtain ⟨xs, _, rfl⟩ := ok
        cases xs <;> simp [pack_eq, tokens]
      simpa [restoreHead] using head.symm
    · simp [restoreHead]
      exact Fin.cons_succ _ _ (⟨i, by omega⟩ : Fin n)

private theorem columns_positions {n m : ℕ} (idx : Fin m → Fin (n + 1))
    (data : Vector (F p) m → Vector (F p) (n + 1)) :
    ∃ xs : List (Col × Fin (n + 1)), xs.length = (n + 1) + n + m ∧
      ∀ path : Path (columns idx data), Path.positions (columns idx data) path = xs := by
  refine ⟨List.ofFn (fun i => (Col.live, i)) ++
    (List.ofFn (fun i : Fin n => (Col.value, i.succ)) ++
      (List.ofFn (fun i => (Col.data, idx i)) ++ [])), by simp; omega, ?_⟩
  exact positions_bind _ _ (positions_column _) fun _ =>
    positions_bind _ _ (positions_column _) fun _ =>
      positions_bind _ _ (positions_column _) fun _ _ => rfl

/-- The raw decoder follows the same schedule on every path. -/
theorem decode_positions (n : ℕ) :
    ∃ xs : List (Col × Fin n), xs.length = 3 * n - 1 ∧
      ∀ path : Path (decode (p := p) n), Path.positions (decode n) path = xs := by
  cases n with
  | zero => exact ⟨[], rfl, fun _ => rfl⟩
  | succ n =>
    rw [show 3 * (n + 1) - 1 = (n + 1) + n + (n + 1) by omega]
    exact columns_positions id id

/-- The canonical decoder also has a fixed address schedule, even on malformed replies. -/
theorem decodeFixed_positions (n : ℕ) :
    ∃ xs : List (Col × Fin n), xs.length = 3 * n - 2 ∧
      ∀ path : Path (decodeFixed (p := p) n), Path.positions (decodeFixed n) path = xs := by
  cases n with
  | zero => exact ⟨[], rfl, fun _ => rfl⟩
  | succ n =>
    rw [show 3 * (n + 1) - 2 = (n + 1) + n + n by omega]
    exact columns_positions Fin.succ restoreHead

/-- Every path has this charge, even when the answers are inconsistent. -/
theorem decode_charge (n : Nat) : ∀ path : Path (decode (p := p) n),
    Path.charge (fun _ => 1) (decode n) path = 3 * n - 1 := by
  obtain ⟨xs, size, fixed⟩ := decode_positions (p := p) n
  intro path
  rw [← positions_length, fixed, size]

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

/-- A reader with at most `b` field replies on a family of inputs has at most
`card V ^ b` different outputs on that family. -/
theorem size_bound {X : Type} [Fintype X] [Fintype V] [Nonempty V] (a : X → I → V)
    (t : FreeM (monomial I V) R) (b : Nat) (h : ∀ x, reads (a x) t ≤ b)
    (sep : Function.Injective (fun x => run (a x) t)) :
    Fintype.card X ≤ Fintype.card V ^ b := by
  refine Path.card_le_pow_of_injective t a (fun _ => 1)
    (fun i x => Vector.replicate 1 (a x i)) ?_ ?_ h
  · intro i x y eq
    simpa using congrArg (fun v : Vector V 1 => v[0]) eq
  · intro x y eq
    simp only [output_ofHandler] at eq
    exact sep eq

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

/-- If changing one answer alone can change the result, the original path visits it. -/
theorem sensitive_mem_positions {I V R : Type} (t : FreeM (monomial I V) R)
    (a : I → V) (i : I)
    (sensitive : ∃ b : I → V, (∀ j, j ≠ i → b j = a j) ∧ run b t ≠ run a t) :
    i ∈ Path.positions t (Path.ofHandler a t) := by
  obtain ⟨b, agree, diff⟩ := sensitive
  by_contra missing
  apply diff
  have eq := Path.ofHandler_eq_of_agree_positions a b t
    (fun j hj => agree j (fun e => missing (e ▸ hj)))
  exact (output_ofHandler b t).symm.trans ((congrArg (output t) eq).trans (output_ofHandler a t))

/-- Every address at which changing the answer alone can change the result
must be read on the original input, even by an adaptive reader. -/
theorem sensitive_le_reads {I V R : Type} (t : FreeM (monomial I V) R)
    (a : I → V) (s : Finset I)
    (sensitive : ∀ i ∈ s, ∃ b : I → V, (∀ j, j ≠ i → b j = a j) ∧ run b t ≠ run a t) :
    s.card ≤ reads a t := by
  classical
  let xs := Path.positions t (Path.ofHandler a t)
  have sub : s ⊆ xs.toFinset := fun i hi =>
    List.mem_toFinset.mpr (sensitive_mem_positions t a i (sensitive i hi))
  rw [reads, ← positions_length]
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le xs)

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
  have eq := vector_reindex_budget_iff e (fun a => run a (decode (p := p) n)) (fun _ => True) b
  simp only [true_implies] at eq
  rw [eq]
  constructor
  · rintro ⟨u, ok, bound⟩
    exact (projection_budget_iff hp n b).mp ⟨u, fun x => (ok _).trans (decode_eq x), bound⟩
  · exact fun hb => ⟨_, fun _ => rfl, (decode_cost n b).mpr hb⟩

/-- A selector that can inspect its input before choosing the program admits zero reads. -/
theorem unrestricted {n : Nat} (x : Input n (F p)) :
    ∃ t : Program p n, t.IsChargeBound (fun _ => 1) 0 ∧ run (cell x) t = opened x :=
  ⟨.pure (opened x), FreeM.isChargeBound_pure _, rfl⟩

end Gadgets.ByteChunks.Reader
