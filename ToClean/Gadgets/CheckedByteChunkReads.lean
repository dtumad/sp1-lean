/-
Authors: Devon Tuma
-/
module

public import ToClean.Gadgets.ByteChunkReads

/-! # Recovering the source tape after Clean has checked its encoding

The first occupied slot starts a chunk. At each later slot, first read
the data bit. A data byte needs its value, and a zero bit needs its live
flag to distinguish a marker from padding. Stop at the first vacant slot.
Only a tape without any occupied later slot requires the first live flag.

`decodeChecked_cost` bounds every path, even on malformed replies.
`decodeChecked_reads` counts the exact reads on a checked input.
`canonical_budget_iff` gives the least worst-case budget for an adaptive reader.
`canonical_fixed_budget_iff` gives the minimum for a fixed list of addresses.
-/

@[expose] public section

open Clean
namespace Gadgets.ByteChunks.Reader
open PFunctor FreeM

variable {p n : ℕ} [Fact p.Prime]

private abbrev Tokens := List (Option (BitVec 8))

/-- Read at most `m` slots beginning at `i`. Accumulate the tokens in reverse
order so that each step adds a token without binding over the remaining reads. -/
private def scan : (m i : ℕ) → i + m = n → Tokens →
    FreeM (monomial (Col × Fin n) (F p)) Tokens
  | 0, _, _, acc => pure acc.reverse
  | m + 1, i, h, acc =>
    let j : Fin n := ⟨i, by omega⟩
    .liftBind (.data, j) fun d =>
      .liftBind ((if d = 1 then .value else .live), j) fun v =>
        if d = 1 ∨ v = 1 then
          let t := if d = 1 then some (BitVec.ofNat 8 v.val) else none
          scan m (i + 1) (by omega) (t :: acc)
        else pure acc.reverse

/-- A nonempty tail implies an initial marker. With an empty tail
one more read distinguishes the empty tape from a single empty chunk. -/
private def finish (ts : Tokens) : Program p (n + 1) :=
  if ts = [] then
    .liftBind (.live, 0) fun b => pure (if b = 1 then [[]] else [])
  else
    pure (ofTokens (none :: ts))

/-- The reader knows the queue capacity, but receives neither its length nor a validity bit. -/
@[no_expose] def decodeChecked : (q : ℕ) → Program p q
  | 0 => pure []
  | n + 1 => (scan n 1 (Nat.add_comm 1 n) []).bind finish

/-! ## Counting requests -/

/-- The optimal worst-case number of requests for canonical queues. -/
def checkedBudget : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => max 3 (2 * (n + 1))

/-- A tape occupying `len` slots includes the marker of each chunk.
Scan two fields per slot after the first, including the first padding slot if present. -/
def checkedReads : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, len => 2 * min n (len - 1 + 1) + if len ≤ 1 then 1 else 0

private theorem scan_charge_aux (m i : ℕ) (h : i + m = n) (acc : Tokens) :
    ∀ path : Path (scan (p := p) m i h acc),
      Path.charge (fun _ => 1) (scan m i h acc) path + 2 * acc.length =
        2 * min (m + acc.length) ((output (scan m i h acc) path).length + 1) := by
  induction m generalizing i acc with
  | zero => simp [scan]
  | succ m ih =>
    rw [scan]
    rintro ⟨d, v, rest⟩
    revert rest
    let t := if d = 1 then some (BitVec.ofNat 8 (ZMod.val v)) else none
    let next := if d = 1 ∨ v = 1 then scan (p := p) (n := n) m (i+1) (by omega) (t :: acc)
      else pure acc.reverse
    change ∀ rest : Path next, 1 + (1 + Path.charge (fun _ => 1) next rest) + 2 * acc.length =
      2 * min (m + 1 + acc.length) ((output next rest).length + 1)
    unfold next
    by_cases go : d = 1 ∨ v = 1
    · rw [ite_eq_left go]
      intro rest
      have step := ih (i + 1) (by omega) (t :: acc) rest
      rw [List.length_cons] at step
      omega
    · rw [ite_eq_right go]
      intro rest
      rw [Path.charge_pure, output_pure, List.length_reverse]
      omega

private theorem scan_charge (m i : ℕ) (h : i + m = n) :
    ∀ path : Path (scan (p := p) m i h []),
      Path.charge (fun _ => 1) (scan m i h []) path =
        2 * min m ((output (scan m i h []) path).length + 1) := by
  simpa using scan_charge_aux (p := p) m i h []

private theorem finish_charge (ts : Tokens) : ∀ path : Path (finish (n := n) (p := p) ts),
    Path.charge (fun _ => 1) (finish ts) path = if ts = [] then 1 else 0 := by
  by_cases empty : ts = []
  · rw [finish, ite_eq_left empty, ite_eq_left empty]
    rintro ⟨_, _⟩
    rfl
  · rw [finish, ite_eq_right empty, ite_eq_right empty]
    exact fun _ => rfl

/-- The bound covers every reply sequence, including inconsistent answers. -/
theorem decodeChecked_cost (n : ℕ) :
    (decodeChecked (p := p) n).IsChargeBound (fun _ => 1) (checkedBudget n) := by
  cases n with
  | zero => rw [decodeChecked]; exact isChargeBound_pure _
  | succ n =>
    rw [decodeChecked]
    refine Path.isChargeBound_of_forall_charge_le (FreeM.programProgress_of_nonempty _) ?_
    intro path
    rw [zero_add, Path.charge_splitBind, scan_charge, finish_charge]
    generalize output _ _ = ts
    cases n <;> cases ts <;> simp [checkedBudget]

/-! ## Reading a packed tape -/

private theorem run_scan (hp : 2^8 < p) (xs : List (List (BitVec 8))) (room : cost xs ≤ n)
    (m i : ℕ) (h : i + m = n) (acc : Tokens) :
    run (cell (pack (p := p) n xs)) (scan m i h acc) = acc.reverse ++ (tokens xs).drop i := by
  have fits : (tokens xs).length ≤ n := (length_tokens xs).trans_le room
  induction m generalizing i acc with
  | zero => rw [scan, List.drop_eq_nil_of_le (by omega), List.append_nil]; rfl
  | succ m ih =>
    let j : Fin n := ⟨i, by omega⟩
    let a := cell (pack (p := p) n xs)
    let d := a (.data, j)
    let v := a ((if d = 1 then .value else .live), j)
    rw [scan]
    change run a (if d = 1 ∨ v = 1 then
      scan m (i + 1) (by omega) ((if d = 1 then some (BitVec.ofNat 8 v.val) else none) :: acc)
      else pure acc.reverse) = _
    by_cases hit : i < (tokens xs).length
    · have hd : d = if (tokens xs)[i].isSome then 1 else 0 := by
        simp [d, a, cell, pack_eq, j, hit]
      have live : a (.live, j) = 1 := by simp [a, cell, pack_eq, ByteBuffer.pack, j, hit]
      have value : a (.value, j) = (((tokens xs)[i].getD 0).toNat : F p) := by
        simp [a, cell, pack_eq, ByteBuffer.pack, j, hit]
      have active : d = 1 ∨ v = 1 := by
        by_cases one : d = 1
        · exact Or.inl one
        · exact Or.inr (by simpa only [v, ite_eq_right one] using live)
      rw [ite_eq_left active, ih, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.drop_eq_getElem_cons hit]
      cases ht : (tokens xs)[i] with
      | none => simp [hd, ht]
      | some b =>
        simp [v, hd, ht, value, ZMod.val_natCast_of_lt (b.isLt.trans hp)]
    · have hd : d = 0 := by
        simp [d, a, cell, pack_eq, j, List.getElem?_eq_none (Nat.le_of_not_gt hit)]
      have hv : v = 0 := by simp [v, hd, a, cell, pack_eq, ByteBuffer.pack, j, hit]
      rw [ite_eq_right (by simp [hd, hv]), List.drop_eq_nil_of_le (Nat.le_of_not_gt hit),
        List.append_nil]
      rfl

/-- A packed input recovers the original tape including empty chunks. -/
theorem decodeChecked_pack (hp : 2^8 < p) (xs : List (List (BitVec 8))) (h : cost xs ≤ n) :
    run (cell (pack (p := p) n xs)) (decodeChecked n) = xs := by
  cases n with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp [cost] at h
  | succ n =>
    erw [decodeChecked, run_bind, run_scan hp xs h, List.reverse_nil, List.nil_append]
    cases xs with
    | nil =>
      change (if cell (pack (p := p) (n+1) []) (.live, 0) = 1 then [[]] else []) = []
      simp [cell, pack_eq, ByteBuffer.pack, tokens]
    | cons bs xs =>
      let ts := (tokens (bs :: xs)).drop 1
      have tokens_eq : none :: ts = tokens (bs :: xs) := rfl
      have live : cell (pack (p := p) (n+1) (bs :: xs)) (.live, 0) = 1 := by
        simp [cell, pack_eq, ByteBuffer.pack, tokens]
      rw [finish]
      split
      next empty =>
        change (if cell _ (.live, 0) = 1 then [[]] else []) = _
        rw [ite_eq_left live]
        have recover := ofTokens_tokens (bs :: xs)
        rw [← tokens_eq, show ts = [] from empty] at recover
        exact (ofTokens_tokens [[]]).symm.trans recover
      next => exact ofTokens_tokens (bs :: xs)

/-- The price depends only on the public capacity and the encoded length. -/
theorem decodeChecked_pack_reads (hp : 2^8 < p) (xs : List (List (BitVec 8))) (h : cost xs ≤ n) :
    reads (cell (pack (p := p) n xs)) (decodeChecked n) = checkedReads n (cost xs) := by
  cases n with
  | zero => rfl
  | succ n =>
    let a := cell (pack (p := p) (n + 1) xs)
    let t := scan (p := p) n 1 (Nat.add_comm 1 n) []
    have selected : output t (Path.ofHandler a t) = (tokens xs).drop 1 :=
      (output_ofHandler a t).trans (run_scan hp xs h n 1 (Nat.add_comm 1 n) [])
    rw [reads, decodeChecked, Path.ofHandler_bind, Path.charge_joinBind, scan_charge,
      finish_charge, checkedReads]
    erw [selected]
    simp only [List.length_drop, List.drop_eq_nil_iff, length_tokens]

/-- The only premise is discharged by the existing Clean queue assertion. -/
theorem decodeChecked_eq (hp : 2^8 < p) {x : Input n (F p)}
    (ok : (circuit n hp).Spec x) : run (cell x) (decodeChecked n) = opened x := by
  obtain ⟨xs, room, rfl⟩ := ok
  exact (decodeChecked_pack hp xs room).trans (opened_pack hp room).symm

/-- The exact charge for each accepted queue. -/
theorem decodeChecked_reads (hp : 2^8 < p) {x : Input n (F p)}
    (ok : (circuit n hp).Spec x) :
    reads (cell x) (decodeChecked n) = checkedReads n (cost (opened x)) := by
  obtain ⟨xs, room, rfl⟩ := ok
  rw [opened_pack hp room]
  exact decodeChecked_pack_reads hp xs room

/-! ## The exact budget at capacity two -/

/-- Five tapes whose encodings use only zeros and ones. -/
def binaryTapes : Fin 5 → List (List (BitVec 8)) :=
  ![[], [[]], [[], []], [[0]], [[1]]]

private theorem five_fit : ∀ i, cost (binaryTapes i) ≤ 2 := by decide

private theorem five_distinct : Function.Injective binaryTapes := by
  have h : ∀ i j, binaryTapes i = binaryTapes j → i = j := by decide
  exact fun {i j} => h i j

private def bit (b : Bool) : F p := if b then 1 else 0

private def wire (i : Fin 5) (a : Col × Fin 2) : Bool :=
  match a with
  | (.live, j) => decide (i.val > j.val)
  | (.value, j) => decide (j.val = 1 ∧ i.val = 4)
  | (.data, j) => decide (j.val = 1 ∧ i.val ≥ 3)

private theorem five_binary (i : Fin 5) :
    (fun a => bit (p := p) (wire i a)) = cell (pack 2 (binaryTapes i)) := by
  funext ⟨c,j⟩
  fin_cases i <;> cases c <;> fin_cases j <;>
    simp [cell, wire, bit, binaryTapes, pack_eq, ByteBuffer.pack, tokens]

/-- Each field on these five inputs is zero or one. Any reader recovering just
these five tapes needs at least twelve reads in total.
The cost can vary with the answers and no bound on other paths is required. -/
theorem binaryTapes_lower (t : Program p 2)
    (correct : ∀ i, run (cell (pack 2 (binaryTapes i))) t = binaryTapes i) :
    12 ≤ ∑ i, reads (cell (pack 2 (binaryTapes i))) t := by
  let h (i : Fin 5) := cell (pack (p := p) 2 (binaryTapes i))
  have sep (a : Col × Fin 2) (i j : Fin 5) :
      (Vector.replicate 1 (wire i a)) = Vector.replicate 1 (wire j a) → h i a = h j a := by
    intro eq
    have same : wire i a = wire j a := by
      simpa using congrArg (fun v : Vector Bool 1 => v[0]) eq
    simp only [h, ← five_binary, same]
  have inj : Function.Injective (fun i => output t (Path.ofHandler (h i) t)) := by
    intro i j eq
    simp only [output_ofHandler] at eq
    exact five_distinct ((correct i).symm.trans (eq.trans (correct j)))
  have le := Path.mul_card_le_sum_charge_add_pow t h (fun _ => 1)
    (fun a i => Vector.replicate 1 (wire i a)) sep inj 3
  rw [Fintype.card_fin] at le
  change 12 ≤ ∑ i, Path.charge (fun _ => 1) t (Path.ofHandler (h i) t)
  omega

/-- The scan attains the minimum sum on this family. It reads three fields for
the two shortest tapes and two fields for each full tape. -/
theorem decodeChecked_binaryTapes (hp : 2^8 < p) :
    ∑ i, reads (cell (pack (p := p) 2 (binaryTapes i))) (decodeChecked 2) = 12 := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ =>
    decodeChecked_pack_reads hp (binaryTapes i) (five_fit i)) ?_
  decide

private theorem two_slot_lower (b : ℕ) (t : Program p 2)
    (costBound : t.IsChargeBound (fun _ => 1) b)
    (correct : ∀ xs, cost xs ≤ 2 → run (cell (pack 2 xs)) t = xs) : 3 ≤ b := by
  have le := (binaryTapes_lower t (fun i => correct _ (five_fit i))).trans
    (Finset.sum_le_sum (fun i _ => reads_le costBound _))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at le
  omega

/-! ## Optimality at every capacity -/

private theorem tail_sensitive (hp : 2^8 < p) (t : Program p (n + 1))
    (correct : ∀ x, (circuit (n + 1) hp).Spec x → run (cell x) t = opened x)
    (b : Bool) (i : Fin n) :
    let a := cell (pack (p := p) (n + 1) [List.replicate n 0])
    ∃ other : Col × Fin (n + 1) → F p,
      (∀ j, j ≠ ((if b then Col.value else Col.data), i.succ) → other j = a j) ∧
      run other t ≠ run a t := by
  let z : List (List (BitVec 8)) := [List.replicate n 0]
  have size : (tokens z).length = n + 1 := by simp [z, tokens]
  have recover (xs : List (List (BitVec 8))) (full : (tokens xs).length = n + 1) :
      run (cell (pack (n + 1) xs)) t = xs := by
    have room := (length_tokens xs).symm.trans full
    exact (correct _ ⟨xs, room.le, rfl⟩).trans (opened_pack hp room.le)
  let alt : Option (BitVec 8) := if b then some 1 else none
  let xs : List (List (BitVec 8)) := ofTokens (none :: (List.replicate n (some 0)).set i.val alt)
  have edit : tokens xs = (tokens z).set i.succ.val alt := by
    simp only [xs, tokens_ofTokens]
    simp [z, tokens]
  have len : (tokens xs).length = (tokens z).length := by rw [edit, List.length_set]
  have before : (tokens z)[i.succ.val]? = some (some 0) := by simp [z, tokens]
  have after : (tokens xs)[i.succ.val]? = some alt := by
    have inside : i.succ.val < (tokens z).length := by rw [size]; exact i.succ.isLt
    rw [edit, List.getElem?_set_self inside]
  refine ⟨cell (pack (n + 1) xs), ?_, ?_⟩
  · rintro ⟨c, j⟩ off
    change cell (pack (p := p) (n + 1) xs) (c, j) = cell (pack (n + 1) z) (c, j)
    cases c <;> simp only [cell, pack_eq, ByteBuffer.pack, Fin.getElem_fin, Vector.getElem_ofFn,
      List.getElem?_toArray, List.getElem?_map, List.length_map, len]
    all_goals
      by_cases h : j = i.succ
      · subst j
        rw [after, before]
        cases b <;> simp [alt]
        exact off rfl
      · have same : (tokens xs)[j.val]? = (tokens z)[j.val]? := by
          rw [edit, List.getElem?_set_ne (fun e => h (Fin.ext e.symm))]
        rw [same]
  · rw [recover xs (len.trans size), recover z size]
    intro same
    rw [same, before] at after
    cases b <;> simp [alt] at after

private theorem tokens_empty_chunks (k : ℕ) :
    tokens (List.replicate k ([] : List (BitVec 8))) = List.replicate k none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ]
    exact congrArg (none :: ·) ih

-- Appending an empty chunk changes just the corresponding live flag.
private theorem live_sensitive (hp : 2^8 < p) (t : Program p n)
    (correct : ∀ x, (circuit n hp).Spec x → run (cell x) t = opened x) (i : Fin n) :
    let a := cell (pack (p := p) n (List.replicate i.val []))
    ∃ other : Col × Fin n → F p,
      (∀ j, j ≠ (Col.live, i) → other j = a j) ∧ run other t ≠ run a t := by
  have recover (k : ℕ) (h : k ≤ n) :
      run (cell (pack n (List.replicate k []))) t = List.replicate k [] := by
    have room : cost (List.replicate k ([] : List (BitVec 8))) ≤ n := by
      rwa [← length_tokens, tokens_empty_chunks, List.length_replicate]
    exact (correct _ ⟨_, room, rfl⟩).trans (opened_pack hp room)
  refine ⟨cell (pack n (List.replicate (i.val + 1) [])), ?_, ?_⟩
  · rintro ⟨c, j⟩ off
    cases c <;> simp only [cell, pack_eq, ByteBuffer.pack, Fin.getElem_fin, Vector.getElem_ofFn,
      List.getElem?_toArray, List.getElem?_map, List.length_map, tokens_empty_chunks,
      List.length_replicate, List.getElem?_replicate]
    · have ne : j.val ≠ i.val := fun e => off (Prod.ext rfl (Fin.ext e))
      exact if_congr (by omega) rfl rfl
    all_goals
      by_cases first : j.val < i.val + 1 <;> by_cases second : j.val < i.val <;>
        simp [first, second]
  · rw [recover _ i.isLt, recover _ i.isLt.le]
    intro same
    simpa using congrArg List.length same

/-- On a full tape of zero bytes, even an adaptive reader correct only on
canonical inputs must visit the value and data bit of every byte. Changing
a zero byte to one changes just its value. Replacing it by a chunk boundary
changes just its data bit, since the value of a marker is already zero. -/
theorem canonical_lower_bound (hp : 2^8 < p) (t : Program p (n + 1))
    (correct : ∀ x, (circuit (n + 1) hp).Spec x → run (cell x) t = opened x) :
    2 * n ≤ reads (cell (pack (n + 1) [List.replicate n 0])) t := by
  let z : List (List (BitVec 8)) := [List.replicate n 0]
  let slots : (Bool × Fin n) ↪ Col × Fin (n + 1) :=
    ⟨fun x => ((if x.1 then Col.value else Col.data), x.2.succ), by
      rintro ⟨a, i⟩ ⟨b, j⟩
      cases a <;> cases b <;> simp⟩
  rw [show 2 * n = (Finset.univ.map slots).card by simp]
  apply sensitive_le_reads t (cell (pack (n + 1) z))
  intro k hk
  obtain ⟨⟨b, i⟩, -, rfl⟩ := Finset.mem_map.mp hk
  exact tail_sensitive hp t correct b i

private theorem one_slot_lower (hp : 2^8 < p) (t : Program p 1)
    (correct : ∀ x, (circuit 1 hp).Spec x → run (cell x) t = opened x) :
    1 ≤ reads (cell (pack 1 [])) t := by
  have hit := sensitive_le_reads t (cell (pack 1 [])) {(.live, 0)} (by
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact live_sensitive hp t correct 0)
  simpa using hit

/-- A uniform bound for recovering every canonical input exists exactly
at or above this threshold. The reader may choose its next address after
each answer. Only its correctness requires a canonical encoding. -/
theorem canonical_budget_iff (hp : 2^8 < p) (q b : ℕ) :
    (∃ t : Program p q, (∀ x, (circuit q hp).Spec x → run (cell x) t = opened x) ∧
      t.IsChargeBound (fun _ => 1) b) ↔ checkedBudget q ≤ b := by
  constructor
  · rintro ⟨t, correct, bound⟩
    match q with
    | 0 => exact Nat.zero_le _
    | 1 => exact (one_slot_lower hp t correct).trans (reads_le bound _)
    | 2 => exact two_slot_lower b t bound fun xs h =>
        (correct _ ⟨xs, h, rfl⟩).trans (opened_pack hp h)
    | n + 3 =>
      have h := (canonical_lower_bound hp t correct).trans (reads_le bound _)
      rw [checkedBudget]
      omega
  · exact fun h => ⟨decodeChecked q, fun _ => decodeChecked_eq hp, (decodeChecked_cost q).mono h⟩

/-- A reader allowed to query the entire vector still needs the same budget if only
the queue is constrained. Correctness is required just for canonical queues. -/
theorem canonical_vector_budget_iff {m : ℕ} (hp : 2 ^ 8 < p)
    (e : Col × Fin n ↪ Fin m) (b : ℕ) :
    (∃ t : FreeM (monomial (Fin m) (F p)) (List (List (BitVec 8))),
      (∀ v : Vector (F p) m, (∃ x, (circuit n hp).Spec x ∧ (fun i => v[e i]) = cell x) →
        run (fun i : Fin m => v[i]) t = run (fun i => v[e i]) (decode n)) ∧
        t.IsChargeBound (fun _ => 1) b) ↔ checkedBudget n ≤ b := by
  refine (vector_reindex_budget_iff e (fun a => run a (decode n))
    (fun a => ∃ x, (circuit n hp).Spec x ∧ a = cell x) b).trans ?_
  constructor
  · rintro ⟨t, correct, cost⟩
    exact (canonical_budget_iff hp n b).mp
      ⟨t, fun x h => (correct _ ⟨x, h, rfl⟩).trans (decode_eq x), cost⟩
  · intro hb
    refine ⟨decodeChecked n, ?_, (decodeChecked_cost n).mono hb⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (decodeChecked_eq hp hx).trans (decode_eq x).symm

/-! ## The cost of using the same field addresses on every canonical input -/

/-- Any fixed set covering the addresses visited on canonical inputs must
contain at least this many fields. The order and number of visits may vary. -/
theorem canonical_footprint_lower_bound (hp : 2^8 < p) (t : Program p n)
    (correct : ∀ x, (circuit n hp).Spec x → run (cell x) t = opened x)
    (s : Finset (Col × Fin n))
    (cover : ∀ x, (circuit n hp).Spec x →
      ∀ j ∈ Path.positions t (Path.ofHandler (cell x) t), j ∈ s) :
    3 * n - 2 ≤ s.card := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    let slots : (Fin (n + 1) ⊕ Bool × Fin n) ↪ Col × Fin (n + 1) :=
      ⟨Sum.elim (fun i => (Col.live, i))
          (fun x => ((if x.1 then Col.value else Col.data), x.2.succ)), by
        rintro (i | ⟨a, i⟩) (j | ⟨b, j⟩)
        · simp
        · cases b <;> simp
        · cases a <;> simp
        · cases a <;> cases b <;> simp⟩
    rw [show 3 * (n + 1) - 2 = (Finset.univ.map slots).card by simp; omega]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    rcases i with i | ⟨b, i⟩
    · have room : cost (List.replicate i.val ([] : List (BitVec 8))) ≤ n + 1 := by
        rw [← length_tokens, tokens_empty_chunks, List.length_replicate]
        exact i.isLt.le
      exact cover _ ⟨_, room, rfl⟩ _ (sensitive_mem_positions t _ _ (live_sensitive hp t correct i))
    · have room : cost [List.replicate n (0 : BitVec 8)] ≤ n + 1 := by simp [cost, Nat.add_comm]
      exact cover _ ⟨_, room, rfl⟩ _ (sensitive_mem_positions t _ _ (tail_sensitive hp t correct b i))

/-- The least budget with a fixed list of addresses. Only canonical inputs
need to agree on the list. Repetitions count towards the budget. -/
theorem canonical_fixed_budget_iff (hp : 2^8 < p) (q b : ℕ) :
    (∃ (t : Program p q) (xs : List (Col × Fin q)),
      (∀ x, (circuit q hp).Spec x → run (cell x) t = opened x) ∧
      (∀ x, (circuit q hp).Spec x → Path.positions t (Path.ofHandler (cell x) t) = xs) ∧
      t.IsChargeBound (fun _ => 1) b) ↔ 3 * q - 2 ≤ b := by
  constructor
  · rintro ⟨t, xs, correct, fixed, bound⟩
    have count := canonical_footprint_lower_bound hp t correct xs.toFinset (by
      intro x ok j hj
      rw [fixed x ok] at hj
      exact List.mem_toFinset.mpr hj)
    have empty : (circuit q hp).Spec (pack q []) := ⟨[], by simp [cost], rfl⟩
    refine (count.trans (List.toFinset_card_le xs)).trans ?_
    rw [← fixed _ empty, positions_length]
    exact reads_le bound _
  · intro h
    obtain ⟨xs, size, fixed⟩ := decodeFixed_positions (p := p) q
    refine ⟨decodeFixed q, xs, fun _ => decodeFixed_eq hp, fun _ _ => fixed _, ?_⟩
    refine Path.isChargeBound_of_forall_charge_le (FreeM.programProgress_of_nonempty _) ?_
    intro path
    rwa [zero_add, ← positions_length, fixed, size]

end Gadgets.ByteChunks.Reader
