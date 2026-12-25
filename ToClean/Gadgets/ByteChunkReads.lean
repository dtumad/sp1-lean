/-
Authors: Devon Tuma
-/
module

public import ToClean.Gadgets.ByteChunks
public import PolyFun.PFunctor.Free.Cost.Measured

/-! # Reading a packed byte queue through individual field requests

The byte queue decoder consumes a whole assignment. To charge access separately, this
module implements the same decoder as one PolyFun program at each public capacity. A
request names a column and position and returns one field. The reader copies the three
columns and decodes its local copy. Its budget counts field requests only.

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

/-- Number of requests on the path selected by the answers. -/
def reads (a : I → V) (t : FreeM (monomial I V) R) : Nat :=
  Path.charge (fun _ => 1) t (Path.ofHandler a t)

private theorem run_bind (a : I → V) (t : FreeM (monomial I V) R)
    (k : R → FreeM (monomial I V) S) :
    run a (t >>= k) = run a (k (run a t)) := by
  simp only [run, FreeM.liftM_bind]
  rfl

private theorem charge_bind (t : FreeM (monomial I V) R) (k : R → FreeM (monomial I V) S)
    {n m : Nat}
    (ht : ∀ p : Path t, Path.charge (fun _ => 1) t p = n)
    (hk : ∀ x (p : Path (k x)), Path.charge (fun _ => 1) (k x) p = m) :
    ∀ p : Path (t >>= k), Path.charge (fun _ => 1) (t >>= k) p = n + m :=
  fun p => (Path.charge_splitBind (c := fun _ => (1 : Nat)) t k p).trans
    (congrArg₂ Nat.add (ht _) (hk _ _))

/-- Read a vector of addresses in index order. -/
def column {n : Nat} (idx : Fin n → I) : FreeM (monomial I V) (Vector V n) :=
  Vector.ofFnM fun i => FreeM.lift (P := monomial I V) (idx i)

private theorem run_column {n : Nat} (a : I → V) (idx : Fin n → I) :
    run a (column idx) = Vector.ofFn fun i => a (idx i) := by
  induction n with
  | zero => simp [column, run]
  | succ n ih =>
    unfold column at ih ⊢
    rw [Vector.ofFnM_succ, Vector.ofFn_succ, run_bind, ih, run_bind]
    rfl

private theorem charge_column {n : Nat} (idx : Fin n → I) :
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

/-- A program over this interface may adapt its addresses to previous field answers. -/
abbrev Program (p n : Nat) := FreeM (monomial (Col × Fin n) (F p)) (List (List (BitVec 8)))

variable {p : Nat} [Fact p.Prime]

/-- The answer is a single existing field cell in the packed source. -/
def cell {n : Nat} (x : Input n (F p)) : Col × Fin n → F p
  | (.live, i) => x.1.1[i]
  | (.value, i) => x.1.2[i]
  | (.data, i) => x.2[i]

/-- Copy all three columns, then use the same byte and chunk decoder as the verifier. -/
def decode (n : Nat) : Program p n := do
  let u ← column fun i => (Col.live, i)
  let v ← column fun i => (Col.value, i)
  let d ← column fun i => (Col.data, i)
  pure (opened ((u, v), d))

theorem decode_eq {n : Nat} (x : Input n (F p)) :
    run (cell x) (decode n) = opened x := by
  rw [decode, run_bind, run_column, run_bind, run_column, run_bind, run_column]
  change opened ((Vector.ofFn (fun i => x.1.1[i]), Vector.ofFn (fun i => x.1.2[i])),
    Vector.ofFn (fun i => x.2[i])) = _
  have get (v : Vector (F p) n) : Vector.ofFn (fun i : Fin n => v[i]) = v := by
    ext i
    simp
  rw [get, get, get]

/-- The read count holds on every path, including inconsistent replies. -/
theorem decode_charge (n : Nat) :
    ∀ path : Path (decode (p := p) n), Path.charge (fun _ => 1) (decode n) path = 3 * n := by
  rw [show 3 * n = n + (n + (n + 0)) by omega]
  unfold decode
  exact charge_bind _ _ (charge_column _) fun _ =>
    charge_bind _ _ (charge_column _) fun _ =>
      charge_bind _ _ (charge_column _) fun _ _ => rfl

/-- The least uniform read bound for this particular decoder. -/
theorem decode_cost (n b : Nat) :
    (decode (p := p) n).IsChargeBound (fun _ => 1) b ↔ 3 * n ≤ b := by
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

theorem measured_cost (n : Nat) : (measured p n).CostAtMost (fun _ => 3 * n) := by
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

/-- Recovering the decoded tape on every queue of positive capacity `n` includes
recovering all `n-1` byte payloads. -/
theorem projection_lower_bound (hp : 2 ^ 8 < p) {bits : Nat} (width : p ≤ 2 ^ bits)
    {n b : Nat} (t : Program p n) (h : t.IsChargeBound (fun _ => 1) b)
    (correct : ∀ x, run (cell x) t = opened x) : 8 * (n - 1) ≤ bits * b := by
  cases n with
  | zero => simp
  | succ n =>
    refine lower_bound width n b t h fun xs hx => ?_
    rw [correct]
    exact opened_pack hp (by simp [Gadgets.ByteChunks.cost, hx, Nat.add_comm])

/-- A selector that can inspect its input before choosing the program admits zero reads. -/
theorem unrestricted {n : Nat} (x : Input n (F p)) :
    ∃ t : Program p n, t.IsChargeBound (fun _ => 1) 0 ∧ run (cell x) t = opened x :=
  ⟨.pure (opened x), FreeM.isChargeBound_pure _, rfl⟩

end Gadgets.ByteChunks.Reader
