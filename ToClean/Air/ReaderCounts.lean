module

public import ToClean.Air.MessageFilter
public import ToClean.Circuit.EmittedInteraction
public import Mathlib.Algebra.BigOperators.Fin

/-! # Counting assigned reads on physical provider rows

Clean's witness scheduler increments the selected provider row for each request. This
addition gives an executable count at every physical row and proves the resulting signed
balance of each encoded message. Rows with equal payloads may receive different numbers
of requests, and rows that serve no requests remain in the ledger at multiplicity zero.
-/

@[expose] public section

namespace Clean.Air.Flat.ReaderCounts

/-- Ordered, occurrence-preserving source attribution. Applying it to two identical queries
selects two occurrences in the returned index list. The supplier list remains untouched. -/
theorem assign {α : Type} {n : Nat} {requests : List α} {eligible : Fin n → Prop} {payload : Fin n → α}
    (covered : ∀ b ∈ requests, ∃ i, eligible i ∧ payload i = b) :
    ∃ indices : List (Fin n), indices.map payload = requests ∧ ∀ i ∈ indices, eligible i := by
  induction requests with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨i,on,same⟩ := covered x (by simp)
    obtain ⟨is,mapped,valid⟩ := ih (fun b h => covered b (List.mem_cons_of_mem _ h))
    exact ⟨i::is,by simp [same,mapped],by simpa only [List.forall_mem_cons] using And.intro on valid⟩

/-- Count uses of each physical index in a single pass through the assigned requests. -/
def counts {n : Nat} (requests : List (Fin n)) : Vector Nat n :=
  requests.foldl (fun totals i => totals.set i.val (totals[i] + 1)) (Vector.replicate n 0)

/-- At each physical position, the accumulated count is its exact natural multiplicity. -/
theorem counts_at {n : Nat} (requests : List (Fin n)) (i : Fin n) :
    (counts requests)[i] = requests.count i := by
  have accumulate (xs : List (Fin n)) (start : Vector Nat n) :
      (xs.foldl (fun (v : Vector Nat n) j => v.set j.val (v[j] + 1)) start)[i] =
        start[i] + xs.count i := by
    induction xs generalizing start with
    | nil => simp
    | cons r rest ih =>
      rw [List.foldl_cons, ih]
      by_cases same : r = i
      · simp [same]; omega
      · have different : r.val ≠ i.val := fun eq => same (Fin.ext eq)
        simp [same, Vector.getElem_set_ne _ _ different]
  have zero : (Vector.replicate n (0 : Nat))[i] = 0 := Vector.getElem_replicate i.isLt
  simpa only [counts, zero, Nat.zero_add] using
    accumulate requests (Vector.replicate n 0)

/-- Sum the natural multiplicities of the selected physical rows. Selection is
per index and the original list can contain arbitrarily many repeated requests. -/
theorem sum_counts {n : Nat} (requests : List (Fin n)) (hit : Fin n → Prop)
    [DecidablePred hit] :
    (∑ i, if hit i then (counts requests)[i] else 0) = requests.countP hit := by
  simpa only [counts_at, Multiset.count_filter, ← Multiset.countP_eq_card_filter,
    Multiset.coe_count, Multiset.coe_countP] using
    Multiset.sum_count_eq_card (s := Finset.univ)
      (m := (requests : Multiset (Fin n)).filter hit) (fun _ _ => Finset.mem_univ _)

/-- The natural counts of all physical rows add to the length of the request sequence. -/
theorem total {n : Nat} (requests : List (Fin n)) :
    (∑ i : Fin n, (counts requests)[i]) = requests.length := by
  simpa using sum_counts requests (fun _ => True)

variable {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row]

/-- Only eligible provider rows can carry nonzero multiplicity. -/
theorem zero_or_eligible {n : Nat} (requests : List (Fin n)) {eligible : Fin n → Prop}
    (assigned : ∀ i ∈ requests, eligible i) (i : Fin n) :
    ((counts requests)[i] : F) = 0 ∨ eligible i := by
  by_cases used : i ∈ requests
  · exact Or.inr (assigned i used)
  · exact Or.inl (by rw [counts_at, List.count_eq_zero.mpr used, Nat.cast_zero])

/-- The signed contribution of each occurrence is selected by its full message. -/
theorem balance_map {α : Type} (xs : List α) (f : α → Interaction F) (msg : Array F) :
    balanceOf (xs.map f) msg =
      (xs.map fun x => if (f x).msg = msg then (f x).signedMult else 0).sum := by
  rw [balanceOf, List.filter_map, List.map_map]
  simpa only [Function.comp_def, List.map_const', List.sum_replicate, smul_zero, add_zero] using
    (List.sum_map_ite (fun x => (f x).msg = msg) (fun x => (f x).signedMult)
      (fun _ => 0) xs).symm

/-- The complete physical push ledger sums the weights of all matching rows.
Weights may be arbitrary field elements, including zero. -/
theorem balance_rows {n : Nat} (ch : Channel F Row) (payload : Fin n → Row F)
    (weights : Fin n → F) (key : Array F) :
    balanceOf (List.ofFn fun i => ch.pushedIfValue (weights i) (payload i)) key =
      ∑ i, if (toElements (payload i)).toArray = key then weights i else 0 := by
  rw [List.ofFn_eq_map, balance_map]
  exact (Fin.sum_univ_def fun i =>
    if (toElements (payload i)).toArray = key then weights i else 0).symm

/-- Grouping unit requests by physical index preserves the signed total of each message,
including when different physical indices carry equal payloads. -/
theorem balance_emitted {n : Nat} (target : Channel F Row) (payload : Fin n → Row F)
    (requests : List (Fin n)) (msg : Array F) :
    balanceOf (List.ofFn fun i : Fin n => target.pushedIfValue ((counts requests)[i] : F) (payload i)) msg =
      (requests.countP (fun i => (toElements (payload i)).toArray = msg) : F) := by
  rw [balance_rows]
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using
    congrArg (fun k : Nat => (k : F))
      (sum_counts requests (fun i => (toElements (payload i)).toArray = msg))

/-- Unit pulls restore the chronological requests regardless of provider order. -/
theorem balance_pulled {α : Type} (target : Channel F Row) (payload : α → Row F)
    (requests : List α) (msg : Array F) :
    balanceOf (requests.map fun i => target.pulledValue (payload i)) msg =
      -(requests.countP (fun i => (toElements (payload i)).toArray = msg) : F) := by
  rw [balanceOf, List.filter_map, List.map_map]
  change ((requests.filter fun i => (toElements (payload i)).toArray = msg).map
    fun _ => -(1 : F)).sum = _
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_neg, mul_one,
    List.countP_eq_length_filter]

/-- The allocated provider and all assigned unit pulls balance on their shared channel. -/
theorem balanced {n : Nat} (target : Channel F Row) (payload : Fin n → Row F) (requests : List (Fin n)) :
    LogUpBalanced ((List.ofFn fun i : Fin n => target.pushedIfValue ((counts requests)[i] : F) (payload i)) ++
      requests.map fun i => target.pulledValue (payload i)) := by
  intro msg
  rw [balanceOf_append, balance_emitted, balance_pulled, add_neg_cancel]

end Clean.Air.Flat.ReaderCounts
