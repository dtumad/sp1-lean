module

public import SP1Clean.Export.BootChangePorts
public import SP1Clean.Native.Operations.WordOrder
import ToClean.Air.GuardedLedger

/-! # Distinct changed-word keys through a sorted copy

The boot compiler may put the edits in any order. A second block of the same size
is sorted by tagged address, with vacant slots at the beginning. One exact channel
ties all cells of the two blocks together. Only consecutive ranks are compared.
-/

public section

open Clean

namespace SP1Clean.Export.BootChangeOrder
open Air.Flat Circuit Semantics FinalMemoryChange

/-- Unit traffic between the two copies of the edit slots. -/
def transfer : Channel SP1Field Entry where
  name := "sp1.boot.change_order"
  Guarantees _ _ := True

variable {n : Nat}

/-- Copy every field, including each slot's occupancy, once in each direction. -/
def ports (original sorted : Var (Opening n) SP1Field) : List (AbstractInteraction SP1Field) :=
  original.toList.map (fun e => (transfer.pushed e).toRaw) ++
    sorted.toList.map (fun e => (transfer.pulled e).toRaw)

/-- The full, unit-weight copy ledger. Repeated vacant slots count separately. -/
@[expose] def ledger (original sorted : Opening n SP1Field) : List (Interaction SP1Field) :=
  original.toList.map transfer.pushedValue ++ sorted.toList.map transfer.pulledValue

theorem eval_ports (original sorted : Var (Opening n) SP1Field) (env : Environment SP1Field) :
    (ports original sorted).map (AbstractInteraction.eval env) =
      ledger (eval env original) (eval env sorted) := by
  simp only [ports, ledger, eval_vector (α := Entry), Vector.toList_map, List.map_append, List.map_map]
  apply congrArg₂ (· ++ ·)
  · apply List.map_congr_left
    intro e _
    exact Channel.eval_pushed (channel := transfer) (env := env) (msg := e)
  · apply List.map_congr_left
    intro e _
    exact Channel.eval_pulled (channel := transfer) (env := env) (msg := e)

private theorem perm_of_units {F : Type} [FiniteField F] (ch : Channel F Entry)
    (original sorted : Opening n F) (fits : n < ringChar F)
    (balanced : LogUpBalanced (original.toList.map ch.pushedValue ++ sorted.toList.map ch.pulledValue)) :
    original.toList.Perm sorted.toList := by
  let records := original.toList.map ch.pushedValue ++ sorted.toList.map ch.pulledValue
  let encodeRow (r : Entry F) := (toElements r).toArray
  have inj : Function.Injective encodeRow :=
    fun _ _ eq => ProvableType.toElements_inj_iff.mp (Vector.toArray_inj.mp eq)
  apply (List.map_perm_map_iff inj).mp
  rw [List.perm_iff_count]
  intro msg
  have all (d : Channel.Direction) :
      activeMessages records d =
        (if d = .push then original else sorted).toList.map encodeRow := by
    cases d <;> simp [activeMessages, records, List.filter_map, Function.comp_def,
      Channel.pushedValue, Channel.pulledValue, encodeRow]
  have ones : ∀ i ∈ records, i.msg = msg → IsBool i.mult := by
    intro i mem _
    rcases List.mem_append.mp mem with mem | mem <;>
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem <;> exact Or.inr rfl
  have totals := balanced msg
  rw [balanceOf_eq_sub_of_isBool ones, sub_eq_zero, ← count_activeMessages,
    ← count_activeMessages, all, all] at totals
  have small (xs : Opening n F) : (xs.toList.map encodeRow).count msg < ringChar F :=
    lt_of_le_of_lt List.count_le_length (by simpa using fits)
  exact Lean.Grind.IsCharP.natCast_eq_iff_of_lt _ (small original) (small sorted) |>.mp totals

/-- Excluding wrap on each side suffices. The sum of the two public capacities
can exceed the field characteristic on the full preset. -/
theorem ledger_iff (original sorted : Opening n SP1Field) (fits : n < SP1Prime) :
    LogUpBalanced (ledger original sorted) ↔ original.toList.Perm sorted.toList := by
  refine ⟨perm_of_units transfer original sorted ?_, transfer.logUp_unit_of_perm⟩
  simpa only [ZMod.ringChar_zmod_n] using fits

/-- The address fits in the three low limbs. The leading digit is zero for a
vacancy, one for a register, and two for an aligned RAM cell. -/
@[expose] def rank {F : Type} [Add F] (x : Entry F) : Word F :=
  #v[x.1.2.address[0], x.1.2.address[1], x.1.2.address[2], x.1.1 + x.1.2.ram]

private theorem eval_rank (env : Environment SP1Field) (e : Var Entry SP1Field) :
    eval env (rank e) = rank (eval env e) := by
  rcases e with ⟨⟨_, k⟩, _⟩
  cases k
  simp [rank, circuit_norm]

private def Separate (x y : Entry SP1Field) : Prop :=
  Word.toNat (rank x) = Word.toNat (rank y) → x.1.1 = 0 ∧ y.1.1 = 0

/-- Equal ranks may only occur at two vacant slots. -/
def Step (x y : Entry SP1Field) : Prop :=
  Word.toNat (rank x) ≤ Word.toNat (rank y) ∧ Separate x y

private theorem compare_iff (a b : Word SP1Field) (u eq : SP1Field)
    (left : Word.isU64 a) (right : Word.isU64 b) (same : eq = if a = b then 1 else 0) :
    u * eq = 0 ↔ (Word.toNat a = Word.toNat b → u = 0) := by
  by_cases hit : a = b
  · simp [same, hit]
  · have diff : Word.toNat a ≠ Word.toNat b := fun h => hit (Word.eq_of_toNat_eq left right h)
    simp [same, hit, diff]

/-- Local order and vacancy check for adjacent edits in the sorted copy. -/
@[expose] def pair : FormalAssertion SP1Field (ProvablePair Entry Entry) where
  main x := do
    let a := rank x.1
    let b := rank x.2
    assertion WordRangeCheck.circuit a
    assertion WordRangeCheck.circuit b
    assertion (WordOrder.circuit false) (a, b)
    let eq ← Gadgets.IsEqual.circuit (α := Word) (a, b)
    assertZero (x.1.1.1 * eq)
    assertZero (x.2.1.1 * eq)
  Spec x := Word.isU64 (rank x.1) ∧ Word.isU64 (rank x.2) ∧ Step x.1 x.2
  computableWitnesses := by computable_witnesses [rank]
  soundness := by
    circuit_proof_start [WordRangeCheck.circuit, WordRangeCheck.Spec, WordRangeCheck.Assumptions,
      WordOrder.circuit, Gadgets.IsEqual.circuit, Gadgets.IsEqual.Spec, Gadgets.IsEqual.Assumptions, eval_rank]
    subst input
    obtain ⟨l, r, ordered, eq, a, b⟩ := h_holds
    exact ⟨l, r, ordered ⟨l, r⟩, fun same =>
      ⟨(compare_iff _ _ _ _ l r eq).mp a same, (compare_iff _ _ _ _ l r eq).mp b same⟩⟩
  completeness := by
    circuit_proof_start [WordRangeCheck.circuit, WordRangeCheck.Spec, WordRangeCheck.Assumptions,
      WordOrder.circuit, Gadgets.IsEqual.circuit, Gadgets.IsEqual.Spec, Gadgets.IsEqual.Assumptions, eval_rank]
    subst input
    obtain ⟨l, r, le, off⟩ := h_spec
    exact ⟨l, r, ⟨⟨l, r⟩, le⟩, (compare_iff _ _ _ _ l r h_env).mpr (fun same => (off same).1),
      (compare_iff _ _ _ _ l r h_env).mpr (fun same => (off same).2)⟩

/-- The same component applies at every neighboring pair of the sorted opening. -/
@[expose] def circuit (n : Nat) : FormalAssertion SP1Field (Opening n) :=
  FormalAssertion.all (List.ofFn fun i : Fin (n-1) =>
    pair.contramap (fun x => (x[i.val], x[i.val + 1])) (fun x => (x[i.val], x[i.val + 1]))
      (fun _ _ => by simp only [circuit_norm, getElem_eval_vector (α := Entry)]))

theorem assumptions (xs : Opening n SP1Field) : (circuit n).Assumptions xs := by
  simp only [circuit, FormalAssertion.all_assumptions, List.forall_mem_ofFn_iff]
  exact fun _ => trivial

theorem circuit_spec (xs : Opening n SP1Field) :
    (circuit n).Spec xs ↔ ∀ i : Fin (n-1), Word.isU64 (rank xs[i.val]) ∧
      Word.isU64 (rank xs[i.val+1]) ∧ Step xs[i.val] xs[i.val+1] := by
  simp only [circuit, FormalAssertion.all_spec, List.forall_mem_ofFn_iff]
  rfl

private theorem separate_perm {xs ys : List (Entry SP1Field)} (same : xs.Perm ys) :
    xs.Pairwise Separate ↔ ys.Pairwise Separate :=
  same.pairwise_iff (fun h eq => (h eq.symm).symm)

private theorem pairwise {xs : Opening n SP1Field} (ok : (circuit n).Spec xs) : xs.toList.Pairwise Separate := by
  let _ : Trans Step Step Step := ⟨fun left right =>
    ⟨left.1.trans right.1, fun eq =>
      ⟨(left.2 (left.1.antisymm (right.1.trans_eq eq.symm))).1,
        (right.2 (right.1.antisymm (eq.symm.trans_le left.1))).2⟩⟩⟩
  have chain : xs.toList.IsChain Step := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [Vector.length_toList] at hi
    rw [Vector.getElem_toList, Vector.getElem_toList]
    exact ((circuit_spec xs).mp ok ⟨i, by omega⟩).2.2
  exact chain.pairwise.imp (fun h => h.2)

/-- Canonical order advice. This does not change the order used by the providers. -/
def sortedCopy (xs : Opening n SP1Field) : Opening n SP1Field :=
  let le := fun a b : Entry SP1Field => decide (Word.toNat (rank a) ≤ Word.toNat (rank b))
  ⟨(xs.toList.mergeSort le).toArray, by simp⟩

/-- Sorting preserves all occupied and vacant slots, even in malformed openings. -/
theorem sortedCopy_perm (xs : Opening n SP1Field) :
    (sortedCopy xs).toList.Perm xs.toList := by
  simp only [sortedCopy, Vector.toList_mk]
  exact List.mergeSort_perm ..

/-- The verifier’s own sorted copy always balances the unit-weight ledger. -/
theorem sortedCopy_balanced (xs : Opening n SP1Field) :
    LogUpBalanced (ledger xs (sortedCopy xs)) :=
  transfer.logUp_unit_of_perm (sortedCopy_perm xs).symm

private theorem sort (xs : Opening n SP1Field) (valid : ∀ e ∈ xs.toList, Word.isU64 (rank e))
    (distinct : xs.toList.Pairwise Separate) :
    LogUpBalanced (ledger xs (sortedCopy xs)) ∧ (circuit n).Spec (sortedCopy xs) := by
  let le := fun a b : Entry SP1Field => decide (Word.toNat (rank a) ≤ Word.toNat (rank b))
  let sorted := xs.toList.mergeSort le
  let ys := sortedCopy xs
  have list : ys.toList = sorted := by simp [ys, sortedCopy, sorted, le]
  have sortedPerm := sortedCopy_perm xs
  have ordered : ys.toList.Pairwise (fun a b => Word.toNat (rank a) ≤ Word.toNat (rank b)) := by
    rw [list]
    exact (List.pairwise_mergeSort (le := le)
      (fun _ _ _ h₁ h₂ => decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
      (fun a b => by simp [le, le_total]) xs.toList).imp (fun h => of_decide_eq_true h)
  have both := ordered.and ((separate_perm sortedPerm).mpr distinct)
  have canonical (i : Nat) (hi : i < n) : Word.isU64 (rank ys[i]) :=
    valid _ (sortedPerm.subset (Vector.mem_toList_iff.mpr (Vector.getElem_mem hi)))
  refine ⟨sortedCopy_balanced xs, (circuit_spec _).mpr ?_⟩
  intro i
  refine ⟨canonical _ _, canonical _ _, ?_⟩
  have adjacent := List.pairwise_iff_getElem.mp both i.val (i.val + 1)
    (by simp; omega) (by simp; omega) (Nat.lt_succ_self _)
  rw [Vector.getElem_toList, Vector.getElem_toList] at adjacent
  exact adjacent

private theorem canonical_rank (x : Option (MemLoc × BitVec 64)) :
    Word.isU64 (rank (encodeSlot (p := SP1Prime) x)) := by
  have small (e : Entry SP1Field) (addr : Word.isU64 e.1.2.address)
      (tag : (e.1.1 + e.1.2.ram).val < 2^16) : Word.isU64 (rank e) :=
    Word.isU64_of_cases (addr 0) (addr 1) (addr 2) tag
  cases x with
  | none => exact small _ (Word.isU64_ofBitVec64 _) (by decide)
  | some e =>
    apply small _ (Word.isU64_ofBitVec64 _)
    obtain ⟨loc, v⟩ := e
    cases loc <;> simp only [encodeSlot, live, encode] <;> decide

private theorem rank_formula (x : Entry SP1Field) (bound : Word.toNat x.1.2.address < 2^48) :
    Word.toNat (rank x) = Word.toNat x.1.2.address + (x.1.1 + x.1.2.ram).val * 2^48 := by
  let a := x.1.2.address
  change a[0].val + a[1].val * 2^16 + a[2].val * 2^32 + (x.1.1 + x.1.2.ram).val * 2^48 = Word.toNat a + _
  change Word.toNat a < 2^48 at bound
  rw [Word.toNat_def] at bound ⊢
  omega

private theorem rank_live (e : MemLoc × BitVec 64) (bound : e.1.busAddress < 2^48) :
    Word.toNat (rank (live (p := SP1Prime) e)) =
      e.1.busAddress + (match e.1 with | .reg _ => 2^48 | .ram _ => 2 * 2^48) := by
  have address : Word.toNat (live (p := SP1Prime) e).1.2.address = e.1.busAddress :=
    endpoint_toNat _ (by omega)
  rw [rank_formula _ (address.trans_lt bound), address]
  congr 1
  obtain ⟨loc, _⟩ := e
  cases loc <;> simp only [live, encode] <;> decide

private theorem separate_iff (x y : Option (MemLoc × BitVec 64))
    (left : ∀ a, x = some a → a.1.busAddress < 2^48)
    (right : ∀ b, y = some b → b.1.busAddress < 2^48) :
    Separate (encodeSlot x) (encodeSlot y) ↔
      ∀ a, x = some a → ∀ b, y = some b → a.1 ≠ b.1 := by
  have vac : Word.toNat (rank (encodeSlot (p := SP1Prime) none)) = 0 := by
    have addr : Word.toNat (encodeSlot (p := SP1Prime) none).1.2.address = 0 :=
      endpoint_toNat 0 (by decide)
    rw [rank_formula _ (addr.trans_lt (by decide)), addr]
    simp [encodeSlot, encode]
  cases x <;> cases y
  · simp [Separate, encodeSlot]
  · rename_i b
    rw [Separate, vac]
    simp only [encodeSlot, rank_live b (right b rfl),
      reduceCtorEq, false_implies, implies_true, iff_true]
    cases b.1 <;> simp
  · rename_i a
    rw [Separate, vac]
    simp only [encodeSlot, rank_live a (left a rfl), reduceCtorEq,
      false_implies, implies_true, iff_true]
    cases a.1 <;> simp
  · rename_i a b
    specialize left a rfl
    specialize right b rfl
    simp only [Separate, encodeSlot, rank_live a left, rank_live b right, Option.some.injEq,
      forall_eq']
    simp only [live, one_ne_zero, and_self, imp_false]
    obtain ⟨a, _⟩ := a
    obtain ⟨b, _⟩ := b
    cases a <;> cases b <;> simp only [MemLoc.busAddress, MemLoc.reg.injEq, MemLoc.ram.injEq,
      BitVec.toNat_eq, ne_eq, reduceCtorEq, not_false_eq_true, iff_true] at * <;> omega

/-- Both checks together imply distinct occupied keys, in any original order. -/
theorem nodup_of_balanced (slots : Vector (Option (MemLoc × BitVec 64)) n) (fits : n < SP1Prime)
    (valid : ∀ e ∈ slots.toList.filterMap id, e.1.busAddress < 2^48)
    {sorted : Opening n SP1Field} (same : LogUpBalanced (ledger (slots.map encodeSlot) sorted))
    (ok : (circuit n).Spec sorted) :
      ((slots.toList.filterMap id).map Prod.fst).Nodup := by
  have bound {x} (mem : x ∈ slots.toList) (a : MemLoc × BitVec 64) (eq : x = some a) :=
    valid a (List.mem_filterMap.mpr ⟨x, mem, eq⟩)
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_filterMap]
  have h := (separate_perm ((ledger_iff _ _ fits).mp same)).mpr (pairwise ok)
  rw [Vector.toList_map, List.pairwise_map] at h
  exact h.imp_of_mem fun a b => (separate_iff _ _ (bound a) (bound b)).mp

/-- Sorting supplies both the local comparison witness and exact unit balance. -/
theorem sortedCopy_valid (slots : Vector (Option (MemLoc × BitVec 64)) n)
    (valid : ∀ e ∈ slots.toList.filterMap id, e.1.busAddress < 2^48)
    (distinct : ((slots.toList.filterMap id).map Prod.fst).Nodup) :
    let xs := slots.map (encodeSlot (p := SP1Prime))
    LogUpBalanced (ledger xs (sortedCopy xs)) ∧ (circuit n).Spec (sortedCopy xs) := by
  have bound {x} (mem : x ∈ slots.toList) (a : MemLoc × BitVec 64) (eq : x = some a) :=
    valid a (List.mem_filterMap.mpr ⟨x, mem, eq⟩)
  apply sort
  · rw [Vector.toList_map]
    intro _ mem
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp mem
    exact canonical_rank e
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_filterMap] at distinct
    rw [Vector.toList_map, List.pairwise_map]
    exact distinct.imp_of_mem fun a b => (separate_iff _ _ (bound a) (bound b)).mpr

end SP1Clean.Export.BootChangeOrder
