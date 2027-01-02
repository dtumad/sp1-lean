module

public import SP1Clean.Semantics.Memory.MemoryTable
public import SP1Clean.Math.WordEquality
public import ToClean.Circuit.EmittedInteraction
public import Clean.Air.Balance
public import ToClean.Air.MessageFilter

/-! # Exact balance of RAM interval endpoints

Each interval adds its byte at the lower endpoint and subtracts it at the upper
endpoint. The signed ledger is the discrete derivative of the represented byte
function. Its balance is equivalent to equality at every address, including
zero-valued gaps. Channel multiplicities from the physical provider have no role
in this comparison.
-/

@[expose] public section

open Clean

namespace SP1Clean.Export.BootRamEdges
open Circuit Semantics

variable {p : Nat} [Fact p.Prime]

/-- The address is a four-limb key so the exclusive end of RAM is representable. -/
def channel : Channel (ZMod p) Word where
  name := "sp1.boot.ram_edges"
  Guarantees _ _ := True

/-- Both endpoints are emissions, with opposite field weights. A byte
difference may be any signed weight, while Clean requires a pull to be
binary. The destination swaps the two endpoints. -/
def ports (reverse : Bool) (rows : List (Var MemoryIntervalRow (ZMod p))) :
    List (AbstractInteraction (ZMod p)) :=
  rows.flatMap fun r =>
    [(channel.emitted r.value (if reverse then r.upper else r.lower)).toRaw,
     (channel.emitted (-r.value) (if reverse then r.lower else r.upper)).toRaw]

/-- No value, range or balance hypothesis is needed to discharge the local
Clean channel obligations, including for negative or zero differences. -/
theorem ports_legal (reverse : Bool) (rows : List (Var MemoryIntervalRow (ZMod p))) :
    ∀ i ∈ ports reverse rows, i.channel = channel.toRaw ∧ i.direction = .push ∧
      ∀ env, i.Requirements env := by
  intro i mem
  obtain ⟨r, _, edge⟩ := List.mem_flatMap.mp mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
  rcases edge with rfl | rfl <;> exact ⟨rfl, rfl, fun _ _ => trivial⟩

/-- The evaluated edge inventory for one side of the comparison. -/
def ledger (reverse : Bool) (rows : List (MemoryIntervalRow (ZMod p))) :
    List (Interaction (ZMod p)) :=
  rows.flatMap fun r =>
    [channel.pushedIfValue r.value (if reverse then r.upper else r.lower),
     channel.pushedIfValue (-r.value) (if reverse then r.lower else r.upper)]

theorem eval_ports (env : Environment (ZMod p)) (reverse : Bool)
    (rows : List (Var MemoryIntervalRow (ZMod p))) :
    (ports reverse rows).map (AbstractInteraction.eval env) =
      ledger reverse (rows.map (eval env)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [ports, ledger, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [ih]
    cases reverse <;> simp only [Bool.false_eq_true, ↓reduceIte, Channel.eval_emitted]
    all_goals simp only [circuit_norm]

theorem ports_length (reverse : Bool) (rows : List (Var MemoryIntervalRow (ZMod p))) :
    (ports reverse rows).length = 2 * rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [ports, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

/-- Both endpoints are canonical and the interval may be empty for padding. -/
def Bounded (r : MemoryIntervalRow (ZMod p)) : Prop :=
  r.lower.isU64 ∧ r.upper.isU64 ∧ r.lower.toNat ≤ r.upper.toNat

/-- Field value supplied by a row at a given byte address. -/
def atByte (q : Nat) (r : MemoryIntervalRow (ZMod p)) : ZMod p :=
  if r.lower.toNat ≤ q ∧ q < r.upper.toNat then r.value else 0

/-- Byte function represented by a sum of intervals, including signed patches. -/
def total (rs : List (MemoryIntervalRow (ZMod p))) (q : Nat) : ZMod p :=
  (rs.map (atByte q)).sum

theorem total_append (rs ts : List (MemoryIntervalRow (ZMod p))) (q : Nat) :
    total (rs ++ ts) q = total rs q + total ts q := by
  simp [total]

private def previous (f : Nat → ZMod p) (q : Nat) : ZMod p :=
  if q = 0 then 0 else f (q - 1)

private theorem delta (r : MemoryIntervalRow (ZMod p)) (h : Bounded r) (q : Nat) :
    (if r.lower.toNat = q then r.value else 0) - (if r.upper.toNat = q then r.value else 0) =
      atByte q r - previous (fun x => atByte x r) q := by
  have le := h.2.2
  unfold atByte previous
  by_cases z : q = 0 <;> simp only [z, ↓reduceIte] <;> split_ifs <;> first | omega | simp

private theorem derivative (rs : List (MemoryIntervalRow (ZMod p))) (reverse : Bool)
    (bounds : ∀ r ∈ rs, Bounded r) (addr : Word (ZMod p)) (canonical : addr.isU64) :
    balanceOf (ledger reverse rs) (toElements (M := Word) addr).toArray =
      (if reverse then -1 else 1) * (total rs addr.toNat - previous (total rs) addr.toNat) := by
  have test (w : Word (ZMod p)) (good : w.isU64) :
      (toElements (M := Word) w).toArray = (toElements (M := Word) addr).toArray ↔
        w.toNat = addr.toNat := by
    rw [Vector.toArray_inj, ProvableType.toElements_inj_iff]
    exact ⟨congrArg Word.toNat, Word.eq_of_toNat_eq good canonical⟩
  induction rs with
  | nil => simp [ledger, balanceOf, total, previous]
  | cons r rs ih =>
    have good := bounds r List.mem_cons_self
    have rest := ih (fun x h => bounds x (List.mem_cons_of_mem _ h))
    have step : previous (total (r :: rs)) addr.toNat =
        previous (fun q => atByte q r) addr.toNat + previous (total rs) addr.toNat := by
      simp only [previous, total, List.map_cons, List.sum_cons]
      split <;> simp
    rw [step, show total (r :: rs) addr.toNat = atByte addr.toNat r + total rs addr.toNat from
      List.sum_cons, add_sub_add_comm, mul_add, ← rest, ← delta r good]
    unfold ledger
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
      balanceOf_cons, balanceOf_cons]
    cases reverse <;> simp only [Channel.pushedIfValue, Interaction.signedMult,
      Bool.false_eq_true, ↓reduceIte, test _ good.1, test _ good.2.1, one_mul, neg_mul]
    all_goals split_ifs <;> ring

private theorem absent (rs : List (MemoryIntervalRow (ZMod p))) (reverse : Bool)
    (bounds : ∀ r ∈ rs, Bounded r) (msg : Array (ZMod p))
    (off : ∀ w : Word (ZMod p), w.isU64 → (toElements (M := Word) w).toArray ≠ msg) :
    balanceOf (ledger reverse rs) msg = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have good := bounds r List.mem_cons_self
    have rest := ih (fun x h => bounds x (List.mem_cons_of_mem _ h))
    unfold ledger at *
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
      balanceOf_cons, balanceOf_cons, rest]
    cases reverse <;> simp [Channel.pushedIfValue, off _ good.1, off _ good.2.1]

variable [Fact (2^17 < p)]

/-- Exact balance recovers every byte without allocating a dense byte array.
No multiplicity bound is required for this field identity. -/
theorem ledger_iff (xs ys : List (MemoryIntervalRow (ZMod p)))
    (left : ∀ r ∈ xs, Bounded r) (right : ∀ r ∈ ys, Bounded r) :
    LogUpBalanced (ledger false xs ++ ledger true ys) ↔
      ∀ q < 2^64, total xs q = total ys q := by
  constructor
  · intro balanced q hq
    induction q with
    | zero =>
      have eq := balanced (toElements (M := Word) (Word.ofBitVec64 (p := p) (BitVec.ofNat 64 0))).toArray
      rw [balanceOf_append, derivative _ _ left _ (Word.isU64_ofBitVec64 _),
        derivative _ _ right _ (Word.isU64_ofBitVec64 _), endpoint_toNat _ hq] at eq
      simpa [previous, ← sub_eq_add_neg, sub_eq_zero] using eq
    | succ q ih =>
      have eq := balanced (toElements (M := Word) (Word.ofBitVec64 (p := p) (BitVec.ofNat 64 (q+1)))).toArray
      rw [balanceOf_append, derivative _ _ left _ (Word.isU64_ofBitVec64 _),
        derivative _ _ right _ (Word.isU64_ofBitVec64 _), endpoint_toNat _ hq] at eq
      simpa [previous, ih (by omega), ← sub_eq_add_neg, sub_eq_zero] using eq
  · intro same msg
    rw [balanceOf_append]
    by_cases ok : ∃ w : Word (ZMod p), w.isU64 ∧ (toElements (M := Word) w).toArray = msg
    · obtain ⟨w, hw, rfl⟩ := ok
      have bound : w.toNat < 2^64 := by
        rw [← Word.toBitVec64_toNat hw]
        exact BitVec.isLt _
      rw [derivative _ _ left _ hw, derivative _ _ right _ hw, same _ bound,
        previous, previous, same _ (show w.toNat - 1 < 2^64 by omega)]
      simp
    · push Not at ok
      rw [absent _ _ left msg ok, absent _ _ right msg ok, zero_add]

end SP1Clean.Export.BootRamEdges
