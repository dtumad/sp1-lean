module

public import ToClean.Air.PackedRows
public import ToClean.Circuit.StaticTable
public import ToClean.Air.StaticProviderCells
public import ToClean.Gadgets.TablePadding

/-! # Static providers built from several optional segments

A fixed array of candidates can have inactive positions anywhere. Clean's
static provider needs a dense prefix in its original order. The ranked
channel moves the payloads into that prefix, independently of their native
lookup counts. The final equality is on every occupied cell, including the
padding needed to round up the height.

This adapter covers providers whose real rows are distinct. Repeated keys
need a separate check for first occurrence before wiring eligibility.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.PackedRows
open Circuit Gadgets

variable {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row] {m : Nat}

/-- A binary prefix and a payload at every potential position. -/
abbrev Bank (Row : TypeMap) (m : Nat) := ProvablePair (fields m) (ProvableVector Row m)

/-- Every padding payload is zero, regardless of what is stored in the
unconstrained part of the auxiliary array. -/
def gate (tag : F) (r : Row F) : StaticTable.Entry Row F :=
  ⟨fromElements ((toElements (M := Row) r).map (tag * ·)), tag⟩

private theorem gate_live (r : Row F) : gate 1 r = ⟨r, 1⟩ := by
  unfold gate
  congr 1
  apply ProvableType.toElements_inj_iff.mp
  rw [ProvableType.toElements_fromElements]
  simp

private theorem gate_off (r : Row F) :
    gate 0 r = ⟨fromElements (Vector.replicate (size Row) 0), 0⟩ := by
  unfold gate
  congr 2
  ext i h
  simp

theorem selected_prefix {R : Type} (xs : List R) (k pad : Nat) :
    selected (((List.replicate k (1 : F) ++ List.replicate pad 0)).zip xs) = xs.take k := by
  have off (xs : List R) (n : Nat) :
      selected ((List.replicate n (0 : F)).zip xs) = [] := by
    induction n generalizing xs with
    | zero => simp [selected]
    | succ n ih =>
      cases xs with
      | nil => simp [selected]
      | cons r xs =>
        simp only [List.replicate_succ, List.zip_cons_cons]
        simpa [selected] using ih xs
  induction k generalizing xs with
  | zero => simp [off]
  | succ k ih =>
    cases xs with
    | nil => simp [selected]
    | cons r xs =>
      simp only [List.replicate_succ, List.cons_append, List.zip_cons_cons, List.take_succ_cons]
      simpa [selected] using congrArg (List.cons r) (ih xs)

omit [ProvableType Row] in
theorem tags_binary {k : Nat} (tags : Vector F m) (payload : Vector (Row F) m)
    (mask : ∀ i : Fin m, tags[i.val] = if i.val < k then 1 else 0) :
    Binary (tags.toList.zip payload.toList) := by
  intro x h
  obtain ⟨j, hj, atPos⟩ := List.mem_iff_getElem.mp (List.of_mem_zip h).1
  have inside : j < m := by simpa using hj
  have bit : tags[j] = if j < k then 1 else 0 := mask ⟨j, inside⟩
  rw [← atPos, Vector.getElem_toList, bit]
  split <;> simp

variable (ch : Channel F (ProvablePair field Row)) (src : List (F × Row F))

/-- The right side of the channel always has the public capacity. -/
def Valid (flags : Vector F m) (bank : Bank Row m F) : Prop :=
  TablePadding.Equations (flags, bank.1) ∧
  LogUpBalanced (ledger ch src (bank.1.toList.zip bank.2.toList))

/-- The proof uses this description only after opening the ranked ledger. -/
def Canonical (xs : List (Row F)) (flags : Vector F m) (bank : Bank Row m F) : Prop :=
  xs.length ≤ m ∧
  (∀ i : Fin m, bank.1[i.val] = if i.val < xs.length then 1 else 0) ∧
  2 ^ Nat.clog 2 xs.length ≤ m ∧
  (∀ i : Fin m, flags[i.val] = if i.val < 2 ^ Nat.clog 2 xs.length then 1 else 0) ∧
  bank.2.toList.take xs.length = xs

omit [ProvableType Row] in
/-- With the padding relation, ordered recovery of the active rows is enough
to force both masks, even when the active list is empty. -/
theorem canonical_spec (xs : List (Row F)) (flags : Vector F m) (bank : Bank Row m F) :
    Canonical xs flags bank ↔ TablePadding.Equations (flags, bank.1) ∧
      selected (bank.1.toList.zip bank.2.toList) = xs := by
  rw [TablePadding.equations_spec]
  constructor
  · rintro ⟨fit, tags, bound, mask, rows⟩
    refine ⟨⟨_, fit, tags, bound, mask⟩, ?_⟩
    rw [TablePadding.prefix_eq _ fit tags, selected_prefix, rows]
  · rintro ⟨⟨k, fit, tags, bound, mask⟩, rows⟩
    rw [TablePadding.prefix_eq _ fit tags, selected_prefix] at rows
    have len : k = xs.length := by simpa [fit] using congrArg List.length rows
    subst k
    exact ⟨fit, tags, bound, mask, rows⟩

private theorem valid_iff (binary : Binary src) (small : src.length + m < ringChar F)
    (flags : Vector F m) (bank : Bank Row m F) :
    Valid ch src flags bank ↔ Canonical (selected src) flags bank := by
  rw [Valid, canonical_spec]
  apply and_congr_right
  intro padding
  obtain ⟨_, _, tags, _, _⟩ := (TablePadding.equations_spec _).mp padding
  rw [ledger_iff ch _ _ binary (tags_binary _ _ tags) (by simpa using small), eq_comm]

theorem canonical_iff (xs : List (Row F)) (flags : Vector F m) :
    (∃ bank, Canonical xs flags bank) ↔ 2 ^ Nat.clog 2 xs.length ≤ m ∧
      ∀ i : Fin m, flags[i.val] = if i.val < 2 ^ Nat.clog 2 xs.length then 1 else 0 := by
  constructor
  · rintro ⟨_, _, _, fit, mask, _⟩
    exact ⟨fit, mask⟩
  · rintro ⟨fit, mask⟩
    have room : xs.length ≤ m := (Nat.le_pow_clog (by decide : 1 < 2) _).trans fit
    let zero : Row F := fromElements (Vector.replicate (size Row) 0)
    let all := xs ++ List.replicate (m - xs.length) zero
    have len : all.length = m := by simp [all, room]
    let values : Vector (Row F) m := ⟨all.toArray, by simpa using len⟩
    have eq : values.toList = all := List.toList_toArray
    refine ⟨(Vector.ofFn (fun i => if i.val < xs.length then 1 else 0), values), room,
      fun i => by simp, fit, mask, ?_⟩
    simp only [eq, all, List.take_left]

omit [ProvableType Row] in
theorem Canonical.value {xs : List (Row F)} {flags : Vector F m} {bank : Bank Row m F}
    (ok : Canonical xs flags bank) (i : Fin m) (h : i.val < xs.length) :
    bank.2[i.val] = xs[i.val] := by
  have eq := congrArg (fun rs => rs[i.val]?) ok.2.2.2.2
  simp only [List.getElem?_take, h, ↓reduceIte, Vector.getElem?_toList,
    Vector.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem h, Option.some.injEq] at eq
  exact eq

variable [DecidableEq (Row F)]

private theorem entry_eq (name : String) (xs : List (Row F)) (unique : xs.Nodup)
    {flags : Vector F m} {bank : Bank Row m F} (ok : Canonical xs flags bank) (i : Fin m) :
    gate bank.1[i.val] bank.2[i.val] = (StaticTable.ofRows name xs).fixedEntry i.val := by
  let t := StaticTable.ofRows name xs
  rw [ok.2.1 i]
  by_cases h : i.val < xs.length
  · have inside : i.val < t.length := h
    have distinct (j : Fin t.length) (prior : j.val < i.val) : t.row j ≠ t.row ⟨i.val, inside⟩ :=
      fun eq => prior.ne (unique.eq_of_getElem_eq j.isLt h eq)
    rw [ite_eq_left h, gate_live, ok.value i h, t.fixedEntry_of_fresh ⟨_, inside⟩ distinct]
    rfl
  · rw [ite_eq_right h, gate_off, StaticTable.fixedEntry, dite_eq_right (show ¬i.val < t.length from h)]

omit [DecidableEq (Row F)] in
/-- Candidate and provider slots share a single ordered channel. Only the
destination bank has to be dense. The native count column is preserved. -/
def Installed (m : Nat) (flags : List F) (rows : List (Array F)) : Prop :=
  ∃ (bits : Vector F m) (bank : Bank Row m F), ∃ counts, bits.toList = flags ∧
    Valid ch src bits bank ∧ StaticTable.Wired bits
      (fun i => gate bank.1[i.val] bank.2[i.val]) counts rows

/-- Exact physical cells for a static table of distinct rows. -/
theorem installed_iff (name : String) (xs : List (Row F)) (unique : xs.Nodup)
    (binary : Binary src) (small : src.length + m < ringChar F) (same : selected src = xs)
    {width : Nat} (input : TableSlots.Input width m F) (mask : (PrefixMask.circuit m).Spec input.1) :
    Installed ch src m input.1.toList (input.2.toList.map Vector.toArray) ↔
      ∃ counts : Vector F (StaticTable.ofRows name xs).height,
        (TableSlots.opened input).map Vector.toArray =
          (StaticTable.ofRows name xs).payloadCells counts.toList := by
  let t := StaticTable.ofRows name xs
  have shape : (∃ bank, Canonical xs input.1 bank) ↔ t.height ≤ m ∧
      ∀ i : Fin m, input.1[i.val] = if i.val < t.height then 1 else 0 :=
    canonical_iff xs input.1
  rw [← t.wired_opened_iff input mask _ (fun b i => gate b.1[i.val] b.2[i.val]) shape
    (fun b ok i _ => entry_eq name xs unique ok i)]
  have valid (b : Bank Row m F) : Valid ch src input.1 b ↔ Canonical xs input.1 b := by
    rw [valid_iff _ _ binary small, same]
  constructor
  · rintro ⟨bs, b, cs, eq, ok, wired⟩
    have sameBits := Vector.toList_inj.mp eq
    subst bs
    exact ⟨b, cs, (valid b).mp ok, wired⟩
  · rintro ⟨b, cs, ok, wired⟩
    exact ⟨_, b, cs, rfl, (valid b).mpr ok, wired⟩

end Clean.Air.Flat.PackedRows
