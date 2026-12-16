module

public import SP1Clean.Math.SP1Field
public import SP1Clean.Semantics.Host.HintQueueWordRecords
public import ToClean.Gadgets.ByteChunks
public import Mathlib.Data.List.Sort

/-! # Physical order of incoming hint words

The persistent queue stores buffers in reverse order. Each pointer contributes
its complete word range, including the final padding word. Strict ordering of
adjacent keys suffices to recover the physical list from a permutation.
-/

@[expose] public section

namespace SP1Clean.Export.BootWordOrder
open Semantics Semantics.HintQueue Gadgets

/-- The field of the native word provider. -/
abbrev Fp := ZMod SP1Prime

/-- Enumerate pointers starting at one and local word indices starting at zero. -/
def rows (xs : List Bytes) : List (WordRecord Fp) :=
  xs.reverse.zipIdx.flatMap fun (bs, i) =>
    (List.range (wordCount bs)).map (WordRecord.encode (i+1) bs)

private theorem word_bound {xs : List Bytes} (fit : ByteChunks.cost xs < 2^48)
    {bs : Bytes} (member : bs ∈ xs.reverse) : wordCount bs ≤ 2^48 := by
  have len : bs.length ≤ (xs.map List.length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_reverse.mp member))
  unfold ByteChunks.cost at fit
  unfold wordCount
  omega

/-- Within the tape bound, neither the pointer guard nor the per-node index
limit removes a row from the native provider. -/
theorem source_eq (xs : List Bytes) (fit : ByteChunks.cost xs < 2^48) :
    sourceWordRows (p := SP1Prime) xs = rows xs := by
  have count : xs.length < 2^48 := (Nat.le_add_right _ _).trans_lt fit
  rw [sourceWordRows, ite_eq_left count, rows, List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp [ofList_size]
  · intro i hi hj
    have inside : i < xs.reverse.length := by simpa using hj
    have read := congrArg (fun bs : List Bytes => bs[i]?) (ofList_bytes xs)
    rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_map, Array.getElem_toList,
      List.getElem?_eq_getElem inside, Option.some.injEq] at read
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, read]
    apply List.ext_getElem
    · simp only [nodeWordRows, List.length_ofFn, List.length_map, List.length_range,
        min_eq_left (word_bound fit (List.getElem_mem inside))]
    · intro j _ _
      simp only [nodeWordRows, List.getElem_ofFn, List.getElem_map, List.getElem_range]

/-- Compare the full decoded pointer first and the local index second. -/
def follows (a b : WordRecord Fp) : Prop :=
  Address.toNat a.pointer < Address.toNat b.pointer ∨
    Address.toNat a.pointer = Address.toNat b.pointer ∧ Address.toNat a.index < Address.toNat b.index

instance : Std.Irrefl follows where
  irrefl a := by simp [follows]

instance : IsTrans (WordRecord Fp) follows where
  trans a b c ab bc := by
    unfold follows at ab bc ⊢
    omega

/-- The row order can be checked at consecutive indices only. -/
theorem ordered_iff (rs : List (WordRecord Fp)) :
    rs.Pairwise follows ↔ ∀ (i : Nat) (hi : i+1 < rs.length), follows rs[i] rs[i+1] :=
  List.isChain_iff_pairwise.symm.trans List.isChain_iff_getElem

/-- Within a buffer the index increases. Between buffers the pointer increases
regardless of byte values, including for repeated and empty buffers. -/
theorem ordered (xs : List Bytes) (fit : ByteChunks.cost xs < 2^48) :
    (rows xs).Pairwise follows := by
  rw [rows, List.pairwise_flatMap]
  constructor
  · rintro ⟨bs, k⟩ member
    have bound : wordCount bs ≤ 2^48 := word_bound fit (List.fst_mem_of_mem_zipIdx member)
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j hi hj lt
    refine Or.inr ⟨rfl, ?_⟩
    simpa only [WordRecord.encode, Address.toNat_ofNat _ ((List.mem_range.mp hi).trans_le bound),
      Address.toNat_ofNat _ ((List.mem_range.mp hj).trans_le bound)] using lt
  · have ptr {p : Bytes × Nat} (h : p ∈ xs.reverse.zipIdx) : p.2 + 1 < 2^48 := by
      have inside : p.2 < xs.length := by simpa using List.snd_lt_of_mem_zipIdx h
      have count : xs.length < 2^48 := (Nat.le_add_right _ _).trans_lt fit
      exact (Nat.succ_le_of_lt inside).trans_lt count
    have indices : (xs.reverse.zipIdx.map Prod.snd).Pairwise (· < ·) := by
      rw [List.zipIdx_map_snd]
      exact List.pairwise_lt_range' 1
    apply (List.pairwise_map.mp indices).imp_of_mem
    rintro ⟨bs, i⟩ ⟨cs, j⟩ hi hj lt x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    apply Or.inl
    simp only [WordRecord.encode, Address.toNat_ofNat _ (ptr hi), Address.toNat_ofNat _ (ptr hj)]
    exact Nat.succ_lt_succ lt

/-- Every position has its own receipt, even when word values coincide. -/
theorem nodup (xs : List Bytes) (fit : ByteChunks.cost xs < 2^48) : (rows xs).Nodup :=
  (ordered xs fit).nodup

/-- A permutation and adjacent key checks identify the original inventory. -/
theorem ordered_perm_iff (xs : List Bytes) (fit : ByteChunks.cost xs < 2^48)
    (rs : List (WordRecord Fp)) :
    rs.Perm (rows xs) ∧ rs.IsChain follows ↔ rs = sourceWordRows (p := SP1Prime) xs := by
  rw [source_eq xs fit]
  constructor
  · rintro ⟨perm, chain⟩
    exact perm.eq_of_pairwise' chain.pairwise (ordered xs fit)
  · rintro rfl
    exact ⟨.rfl, (ordered xs fit).isChain⟩

end SP1Clean.Export.BootWordOrder
