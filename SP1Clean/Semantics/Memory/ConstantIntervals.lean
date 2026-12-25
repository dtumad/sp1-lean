module

public import Mathlib.Data.Finset.Sort

/-! # Canonical constant runs of a bounded memory view

An exact finite set of interior changes determines a minimal partition. Byte and aligned
word addresses use the same construction, including the zero-length domain.
-/

@[expose] public section

namespace SP1Clean.Semantics

/-- A constant memory value on a half-open interval in the corresponding address units. -/
structure MemoryInterval (α : Type := BitVec 8) where
  /-- Inclusive first address. -/
  lower : ℕ
  /-- Exclusive end address. -/
  upper : ℕ
  /-- The common value throughout the interval. -/
  value : α
deriving DecidableEq, Repr

namespace MemoryInterval

variable {α : Type}

/-- Membership in a half-open interval. -/
def Contains (interval : MemoryInterval α) (address : ℕ) : Prop :=
  interval.lower ≤ address ∧ address < interval.upper

instance (interval : MemoryInterval α) (address : ℕ) : Decidable (interval.Contains address) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Select all nonempty intersections in physical order from a prepared row inventory. -/
def intersectingRows (rows : List (MemoryInterval α)) (first stop : ℕ) : List (MemoryInterval α) :=
  rows.filter fun r => decide (max first r.lower < min stop r.upper)

end MemoryInterval

/-- The finite addresses at which a bounded read function changes from its preceding value. -/
structure MemoryInterval.ChangePoints {α : Type} (read : ℕ → α) (limit : ℕ) where
  /-- Strictly interior changes in the represented address window. -/
  points : Finset ℕ
  /-- Every genuine change occurs in the inventory. -/
  mem_iff : ∀ i, i ∈ points ↔ 0 < i ∧ i < limit ∧ read (i - 1) ≠ read i

namespace MemoryInterval.ChangePoints

variable {α : Type} {read : ℕ → α} {limit : ℕ}

/-- An interior change is either in the sparse support or immediately after it. -/
def ofSupport [Zero α] [DecidableEq α] (read : ℕ → α) (limit : ℕ) (support : Finset ℕ)
    (outside : ∀ n < limit, n ∉ support → read n = 0) : ChangePoints read limit where
  points := (support ∪ support.image Nat.succ).filter fun n => 0 < n ∧ n < limit ∧ read (n-1) ≠ read n
  mem_iff n := by
    rw [Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    by_cases live : n ∈ support
    · exact Finset.mem_union_left _ live
    · apply Finset.mem_union_right _
      refine Finset.mem_image.mpr ⟨n-1, ?_, by omega⟩
      by_contra absent
      exact h.2.2 ((outside _ (by omega) absent).trans (outside n h.2.1 live).symm)

/-- The number of changes is bounded by twice the number of possible nonzero positions. -/
theorem ofSupport_card [Zero α] [DecidableEq α] (read : ℕ → α) (limit : ℕ) (support : Finset ℕ)
    (outside : ∀ n < limit, n ∉ support → read n = 0) :
    (ofSupport read limit support outside).points.card ≤ 2 * support.card := by
  have bound : (support.image Nat.succ).card ≤ support.card := Finset.card_image_le
  calc
    _ ≤ (support ∪ support.image Nat.succ).card := Finset.card_filter_le ..
    _ ≤ support.card + (support.image Nat.succ).card := Finset.card_union_le ..
    _ ≤ _ := by omega

/-- Emit one row for each consecutive pair of boundaries, ending at the public limit. -/
private def runRows (read : ℕ → α) (limit lower : ℕ) : List ℕ → List (MemoryInterval α)
  | [] => if lower < limit then [⟨lower, limit, read lower⟩] else []
  | next :: rest => ⟨lower, next, read lower⟩ :: runRows read limit next rest

private theorem runRows_length (read : ℕ → α) (limit lower : ℕ) (cuts : List ℕ)
    (ordered : (lower :: cuts).Pairwise (· < ·)) (bounded : ∀ n ∈ cuts, n < limit) :
    (runRows read limit lower cuts).length = cuts.length + if lower < limit then 1 else 0 := by
  induction cuts generalizing lower with
  | nil => simp only [runRows, List.length_nil, Nat.zero_add]; split <;> rfl
  | cons next rest ih =>
    have low := (List.pairwise_cons.mp ordered).1 next (by simp)
    have hi := bounded next (by simp)
    simp [runRows, ih next (List.pairwise_cons.mp ordered).2 (fun n hn => bounded n (List.mem_cons_of_mem _ hn)),
      hi, low.trans hi, Nat.add_assoc]

private theorem runRows_bounds (read : ℕ → α) (limit lower : ℕ) (cuts : List ℕ)
    (ordered : (lower :: cuts).Pairwise (· < ·)) (bounded : ∀ n ∈ cuts, n < limit)
    (row : MemoryInterval α) (member : row ∈ runRows read limit lower cuts) :
    lower ≤ row.lower ∧ row.lower < row.upper ∧ row.upper ≤ limit ∧ row.value = read row.lower ∧
    (row.upper = limit ∨ row.upper ∈ cuts) ∧
    ∀ n ∈ cuts, ¬ (row.lower < n ∧ n < row.upper) := by
  induction cuts generalizing lower with
  | nil =>
    simp only [runRows] at member
    split at member
    · obtain rfl := List.mem_singleton.mp member
      simp_all
    · simp at member
  | cons next rest ih =>
    have first := (List.pairwise_cons.mp ordered).1 next (by simp)
    have tail := (List.pairwise_cons.mp ordered).2
    have nextBound := bounded next (by simp)
    rcases List.mem_cons.mp member with rfl | later
    · refine ⟨le_rfl, first, nextBound.le, rfl, Or.inr (by simp), ?_⟩
      intro n hn between
      rcases List.mem_cons.mp hn with rfl | hn
      · exact (lt_irrefl _) between.2
      · exact (lt_asymm between.2) ((List.pairwise_cons.mp tail).1 _ hn)
    · obtain ⟨lo, nonempty, hi, value, upper, absent⟩ :=
        ih next tail (fun n hn => bounded n (List.mem_cons_of_mem _ hn)) later
      refine ⟨first.le.trans lo, nonempty, hi, value,
        upper.imp_right (List.mem_cons_of_mem _), ?_⟩
      intro n hn between
      rcases List.mem_cons.mp hn with rfl | hn
      · omega
      · exact absent n hn between

private theorem runRows_count (read : ℕ → α) (limit lower query : ℕ) (cuts : List ℕ)
    (ordered : (lower :: cuts).Pairwise (· < ·)) (bounded : ∀ n ∈ cuts, n < limit) :
    (runRows read limit lower cuts).countP (fun row => decide (row.Contains query)) =
      if lower ≤ query ∧ query < limit then 1 else 0 := by
  have indicator (lo hi : ℕ) :
      (if decide ((MemoryInterval.mk lo hi (read lo)).Contains query) then (1 : ℕ) else 0) =
        if lo ≤ query ∧ query < hi then 1 else 0 := by
    change (if decide (lo ≤ query ∧ query < hi) = true then 1 else 0) = _
    split
    · next h => exact (ite_eq_left (of_decide_eq_true h)).symm
    · next h => exact (ite_eq_right (fun inside => h (decide_eq_true inside))).symm
  induction cuts generalizing lower with
  | nil =>
    rw [runRows]
    split
    · rw [List.countP_cons, List.countP_nil, Nat.zero_add, indicator]
    · simp only [List.countP_nil]
      rw [ite_eq_right (by omega)]
  | cons next rest ih =>
    have first := (List.pairwise_cons.mp ordered).1 next (by simp)
    have hi := bounded next (by simp)
    rw [runRows, List.countP_cons, ih next (List.pairwise_cons.mp ordered).2 (fun n hn => bounded n (List.mem_cons_of_mem _ hn)), indicator]
    split_ifs <;> omega

/-- Sorted, nonempty constant intervals covering the entire address window. -/
@[no_expose] def rows (cuts : ChangePoints read limit) : List (MemoryInterval α) :=
  runRows read limit 0 cuts.points.sort

private theorem ordered (cuts : ChangePoints read limit) : (0 :: cuts.points.sort).Pairwise (· < ·) :=
  List.pairwise_cons.mpr ⟨fun n hn => ((cuts.mem_iff n).mp ((Finset.mem_sort _).mp hn)).1,
    cuts.points.sortedLT_sort.pairwise⟩

private theorem bounded (cuts : ChangePoints read limit) : ∀ n ∈ cuts.points.sort, n < limit :=
  fun n hn => ((cuts.mem_iff n).mp ((Finset.mem_sort _).mp hn)).2.1

/-- The partition has one row per run in a nonempty window. -/
theorem length (cuts : ChangePoints read limit) : cuts.rows.length = cuts.points.card + if 0 < limit then 1 else 0 := by
  simpa [rows] using runRows_length read limit 0 _ cuts.ordered cuts.bounded

/-- Even a dense partition has at most one run per address in the window. -/
theorem length_le_limit (cuts : ChangePoints read limit) : cuts.rows.length ≤ limit := by
  rw [cuts.length]
  by_cases positive : 0 < limit
  · rw [ite_eq_left positive]
    have subset : insert 0 cuts.points ⊆ Finset.range limit := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | interior
      · exact Finset.mem_range.mpr positive
      · exact Finset.mem_range.mpr ((cuts.mem_iff a).mp interior).2.1
    have bound := Finset.card_le_card subset
    simpa only [Finset.card_insert_of_notMem (show 0 ∉ cuts.points by simp [cuts.mem_iff]), Finset.card_range] using bound
  · obtain rfl : limit = 0 := by omega
    have empty : cuts.points = ∅ := by ext a; simp [cuts.mem_iff]
    simp [empty]

/-- Every in-range address selects exactly one row. -/
theorem count (cuts : ChangePoints read limit) (q : ℕ) :
    cuts.rows.countP (fun r => decide (r.Contains q)) = if q < limit then 1 else 0 := by
  simpa [rows] using runRows_count read limit 0 q _ cuts.ordered cuts.bounded

/-- Each row ends at an actual change or at the end of the window. -/
theorem bounds (cuts : ChangePoints read limit) {r : MemoryInterval α} (member : r ∈ cuts.rows) :
    r.lower < r.upper ∧ r.upper ≤ limit ∧ (r.upper = limit ∨ r.upper ∈ cuts.points) := by
  obtain ⟨_,lo,hi,_,last,_⟩ := runRows_bounds read limit 0 _ cuts.ordered cuts.bounded r member
  exact ⟨lo,hi,last.imp_right (Finset.mem_sort _).mp⟩

/-- Reading an address in a row yields the common value of that row. -/
theorem sound (cuts : ChangePoints read limit) {r : MemoryInterval α} (member : r ∈ cuts.rows)
    (q : ℕ) (inside : r.Contains q) : q < limit ∧ read q = r.value := by
  obtain ⟨_, _, hi, value, _, absent⟩ := runRows_bounds read limit 0 _ cuts.ordered cuts.bounded r member
  refine ⟨inside.2.trans_le hi, ?_⟩
  obtain ⟨lo, lt⟩ := inside
  induction q, lo using Nat.le_induction with
  | base => exact value.symm
  | succ q low ih =>
    have unchanged : read q = read (q + 1) := by
      by_contra differs
      apply absent (q + 1) ((Finset.mem_sort _).mpr ((cuts.mem_iff _).mpr ⟨by omega, by omega, by simpa using differs⟩))
      exact ⟨by omega, lt⟩
    exact unchanged.symm.trans (ih (by omega))

/-- Every bounded address has an interval in the generated partition. -/
theorem covers (cuts : ChangePoints read limit) {q : ℕ} (inside : q < limit) : ∃ r ∈ cuts.rows, r.Contains q := by
  by_contra! none
  have empty : cuts.rows.countP (fun row => decide (row.Contains q)) = 0 :=
    List.countP_eq_zero.mpr (fun row hr => by simpa using none row hr)
  rw [cuts.count, ite_eq_left inside] at empty
  contradiction

/-- The rows needed for a half-open query, in order, retaining the complete fixed payload of each row. -/
def intersecting (cuts : ChangePoints read limit) (first stop : ℕ) : List (MemoryInterval α) :=
  intersectingRows cuts.rows first stop

@[simp] theorem mem_intersecting (cuts : ChangePoints read limit) (first stop : ℕ) (r : MemoryInterval α) :
    r ∈ cuts.intersecting first stop ↔ r ∈ cuts.rows ∧ max first r.lower < min stop r.upper := by
  simp [intersecting,intersectingRows]

/-- An empty or reversed query demands no fixed rows. -/
theorem intersecting_empty (cuts : ChangePoints read limit) {first stop : ℕ} (empty : stop ≤ first) :
    cuts.intersecting first stop = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r member
  have := ((cuts.mem_intersecting first stop r).mp member).2
  omega

private theorem runRows_lower (lower : ℕ) (points : List ℕ) (r : MemoryInterval α)
    (member : r ∈ runRows read limit lower points) : r.lower = lower ∨ r.lower ∈ points := by
  induction points generalizing lower with
  | nil =>
    simp only [runRows] at member
    split at member
    · cases List.mem_singleton.mp member
      exact Or.inl rfl
    · cases member
  | cons point rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons.mpr (ih point later))

/-- An interval is a physical row exactly when its endpoints are consecutive boundaries
and it carries the value at its lower endpoint. This also handles an empty address window. -/
theorem mem_rows_iff (cuts : ChangePoints read limit) (r : MemoryInterval α) :
    r ∈ cuts.rows ↔ r.lower < r.upper ∧ r.upper ≤ limit ∧ r.value = read r.lower ∧
      (r.lower = 0 ∨ r.lower ∈ cuts.points) ∧ (r.upper = limit ∨ r.upper ∈ cuts.points) ∧
      ∀ a ∈ cuts.points, ¬ (r.lower < a ∧ a < r.upper) := by
  have forward (t : MemoryInterval α) (h : t ∈ cuts.rows) := runRows_bounds read limit 0 _ cuts.ordered cuts.bounded t h
  constructor
  · intro h
    obtain ⟨_, lo, hi, value, upper, interior⟩ := forward r h
    exact ⟨lo, hi, value, (runRows_lower 0 _ r h).imp_right (Finset.mem_sort _).mp,
      upper.imp_right (Finset.mem_sort _).mp, fun a ha => interior a ((Finset.mem_sort _).mpr ha)⟩
  · rintro ⟨nonempty, bounded, value, start, stop, interior⟩
    obtain ⟨t, ht, lo, hi⟩ := cuts.covers (nonempty.trans_le bounded)
    obtain ⟨_, _, tBound, tValue, tStop, tInterior⟩ := forward t ht
    have lower : t.lower = r.lower := by
      rcases start with h | h
      · omega
      · exact le_antisymm lo (le_of_not_gt fun lt => tInterior _ ((Finset.mem_sort _).mpr h) ⟨lt,hi⟩)
    have upper : t.upper = r.upper := by
      apply le_antisymm
      · rcases stop with h | h
        · omega
        · exact le_of_not_gt fun lt => tInterior _ ((Finset.mem_sort _).mpr h) ⟨lower ▸ nonempty,lt⟩
      · rcases tStop with h | h
        · omega
        · exact le_of_not_gt fun lt => interior _ ((Finset.mem_sort _).mp h) ⟨hi,lt⟩
    have same : t = r := by cases t; cases r; simp_all only
    exact same ▸ ht

private theorem intersect_count (read : ℕ → α) (limit lower first stop : ℕ) (points : List ℕ)
    (ordered : (lower :: points).Pairwise (· < ·)) (below : ∀ i ∈ points, i < limit)
    (nonempty : first < stop) (inside : stop ≤ limit) :
    (runRows read limit lower points).countP (fun r => decide (max first r.lower < min stop r.upper)) =
      points.countP (fun i => decide (first < i ∧ i < stop)) + if lower < stop then 1 else 0 := by
  induction points generalizing lower with
  | nil =>
    simp only [runRows, List.countP_nil, Nat.zero_add]
    split
    · simp only [List.countP_cons, List.countP_nil, Nat.zero_add, decide_eq_true_eq, max_lt_iff, lt_min_iff]
      split_ifs <;> omega
    · simp only [List.countP_nil]
      split_ifs <;> omega
  | cons next rest ih =>
    have prior := (List.pairwise_cons.mp ordered).1 next List.mem_cons_self
    rw [runRows, List.countP_cons, List.countP_cons,
      ih next (List.pairwise_cons.mp ordered).2 (fun i hi => below i (List.mem_cons_of_mem _ hi))]
    simp only [decide_eq_true_eq, max_lt_iff, lt_min_iff]
    split_ifs <;> omega

/-- Each change strictly inside a nonempty span requires one additional physical lookup. -/
theorem intersecting_length (cuts : ChangePoints read limit) {first stop : ℕ} (nonempty : first < stop)
    (inside : stop ≤ limit) : (cuts.intersecting first stop).length =
      (cuts.points.filter (fun i => first < i ∧ i < stop)).card + 1 := by
  have num := intersect_count read limit 0 first stop _ cuts.ordered cuts.bounded nonempty inside
  rw [intersecting, intersectingRows, ← List.countP_eq_length_filter]
  rw [rows, num, ite_eq_left (by omega : 0 < stop)]
  congr 1
  rw [List.countP_eq_length_filter]
  have nodup := cuts.points.sort_nodup (· ≤ ·)
  simpa using (List.toFinset_card_of_nodup (nodup.filter (fun i => decide (first < i ∧ i < stop)))).symm

/-- A nonempty span uses a single row exactly when every value throughout that span agrees. -/
theorem covers_span_iff (cuts : ChangePoints read limit) {first stop : ℕ} (nonempty : first < stop)
    (bounded : stop ≤ limit) (value : α) :
    (∃ r ∈ cuts.rows, r.lower ≤ first ∧ stop ≤ r.upper ∧ r.value = value) ↔
      ∀ i, first ≤ i → i < stop → read i = value := by
  constructor
  · rintro ⟨r,member,lo,hi,rfl⟩ i before after
    exact (cuts.sound member i ⟨lo.trans before, after.trans_le hi⟩).2
  · intro constant
    obtain ⟨r,member,lo,inside⟩ := cuts.covers (nonempty.trans_le bounded)
    refine ⟨r, member, lo, ?_, ((cuts.sound member first ⟨lo,inside⟩).2).symm.trans (constant first le_rfl nonempty)⟩
    by_contra! endsEarly
    rcases (cuts.bounds member).2.2 with endWindow | change
    · omega
    · exact ((cuts.mem_iff _).mp change).2.2
        ((constant (r.upper - 1) (by omega) (by omega)).trans (constant r.upper inside.le endsEarly).symm)

/-- Equal bounded read functions give identical partitions, independent of their sparse representations. -/
theorem congr {other : ℕ → α} (left : ChangePoints read limit) (right : ChangePoints other limit)
    (same : ∀ n < limit, read n = other n) : left.rows = right.rows := by
  have eqn : left.points = right.points := by
    ext a
    rw [left.mem_iff, right.mem_iff]
    by_cases h : a < limit
    · rw [same a h, same (a-1) (by omega)]
    · simp [h]
  rw [rows,rows,eqn]
  have aux (lo : ℕ) (points : List ℕ) (inside : ∀ a ∈ points, a < limit)
      (begins : lo < limit) : runRows read limit lo points = runRows other limit lo points := by
    induction points generalizing lo with
    | nil => simp [runRows, same lo begins]
    | cons next rest ih =>
      rw [runRows, runRows, same lo begins, ih next (fun a ha => inside a (List.mem_cons_of_mem _ ha)) (inside next (by simp))]
  by_cases positive : 0 < limit
  · exact aux _ _ right.bounded positive
  · obtain rfl : limit = 0 := by omega
    have empty : right.points = ∅ := by ext a; simp [right.mem_iff]
    simp [empty, runRows]

/-- A sound interval cover requires a distinct start address for each real change. -/
theorem minimal (cuts : ChangePoints read limit) (rs : List (MemoryInterval α))
    (cover : ∀ a < limit, ∃ r ∈ rs, r.Contains a)
    (agrees : ∀ r ∈ rs, ∀ a, r.Contains a → read a = r.value) : cuts.rows.length ≤ rs.length := by
  rw [cuts.length]
  by_cases positive : 0 < limit
  · rw [ite_eq_left positive]
    have begins : insert 0 cuts.points ⊆ (rs.map MemoryInterval.lower).toFinset := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | change
      · obtain ⟨r,mem,lo,_⟩ := cover 0 positive
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,mem,Nat.eq_zero_of_le_zero lo⟩)
      · have h := (cuts.mem_iff _).mp change
        obtain ⟨r,mem,lo,hi⟩ := cover a h.2.1
        have starts : r.lower = a := by
          by_contra different
          exact h.2.2 ((agrees r mem (a-1) ⟨by omega, by omega⟩).trans (agrees r mem a ⟨lo,hi⟩).symm)
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,mem,starts⟩)
    have start : 0 ∉ cuts.points := by simp [cuts.mem_iff]
    have lower := Finset.card_le_card begins
    rw [Finset.card_insert_of_notMem start] at lower
    simpa only [List.length_map] using lower.trans (List.toFinset_card_le _)
  · obtain rfl : limit = 0 := by omega
    have empty : cuts.points = ∅ := by ext a; simp [cuts.mem_iff]
    simp [empty]

end MemoryInterval.ChangePoints

namespace MemoryInterval

variable {α : Type} {read : ℕ → α} {limit start : ℕ} {previous : Option α}

/-- A row-local description of maximal runs. Consecutive rows abut and change
value. The last row stops exactly at the end of the window. -/
def Partition (limit : ℕ) : ℕ → Option α → List (MemoryInterval α) → Prop
  | lower, _, [] => lower = limit
  | lower, prev, r :: rs => r.lower = lower ∧ lower < r.upper ∧ prev ≠ some r.value ∧
      Partition limit r.upper (some r.value) rs

theorem Partition.le {rs : List (MemoryInterval α)} (h : Partition limit start previous rs) :
    start ≤ limit := by
  induction rs generalizing start previous with
  | nil => exact Nat.le_of_eq h
  | cons r rs ih => exact h.2.1.le.trans (ih h.2.2.2)

/-- A complete ordered partition representing a given function is unique. -/
theorem Partition.unique {xs ys : List (MemoryInterval α)}
    (left : Partition limit start previous xs) (right : Partition limit start previous ys)
    (sound : ∀ x ∈ xs, ∀ q, x.Contains q → read q = x.value)
    (agrees : ∀ y ∈ ys, ∀ q, y.Contains q → read q = y.value) : xs = ys := by
  have end_le {start : ℕ} {x y : MemoryInterval α} {rs : List (MemoryInterval α)}
      (base : y.lower = start) (stop : y.upper ≤ limit) (value : x.value = y.value)
      (first : start < x.upper) (tail : Partition limit x.upper (some x.value) rs)
      (each : ∀ r ∈ rs, ∀ q, r.Contains q → read q = r.value)
      (other : ∀ q, y.Contains q → read q = y.value) : y.upper ≤ x.upper := by
    cases rs with
    | nil =>
      change x.upper = limit at tail
      rwa [tail]
    | cons r rs =>
      by_contra! lt
      obtain ⟨eq, hi, ne, _⟩ := tail
      have old := other x.upper ⟨base ▸ first.le, lt⟩
      have new := each r List.mem_cons_self x.upper ⟨eq.le, hi⟩
      exact ne (congrArg some (value.trans (old.symm.trans new)))
  induction xs generalizing ys start previous with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have lt := right.2.1.trans_le (Partition.le right.2.2.2)
      exact (lt.ne left).elim
  | cons x xs ih =>
    cases ys with
    | nil =>
      have lt := left.2.1.trans_le (Partition.le left.2.2.2)
      exact (lt.ne right).elim
    | cons y ys =>
      obtain ⟨lx, hx, _, px⟩ := left
      obtain ⟨ly, hy, _, py⟩ := right
      simp only [List.forall_mem_cons] at sound agrees
      have value := (sound.1 start ⟨lx.le, hx⟩).symm.trans (agrees.1 start ⟨ly.le, hy⟩)
      have same : x.upper = y.upper :=
        le_antisymm (end_le lx (Partition.le px) value.symm hy py agrees.2 sound.1)
          (end_le ly (Partition.le py) value hx px sound.2 agrees.1)
      have eq : x = y := by cases x; cases y; simp_all only
      subst y
      exact congrArg (x :: ·) (ih px py sound.2 agrees.2)

namespace ChangePoints

/-- The sparse generator returns its maximal intervals in physical order. -/
theorem partition (cuts : ChangePoints read limit) : Partition limit 0 none cuts.rows := by
  have aux (lo : ℕ) (prev : Option α) (points : List ℕ)
      (ordered : (lo :: points).Pairwise (· < ·))
      (bound : ∀ n ∈ points, n < limit)
      (inside : ∀ r ∈ runRows read limit lo points, r ∈ cuts.rows)
      (upper : lo ≤ limit) (different : prev ≠ some (read lo)) :
      Partition limit lo prev (runRows read limit lo points) := by
    induction points generalizing lo prev with
    | nil =>
      rw [runRows]
      split
      · next lt => exact ⟨rfl, lt, different, rfl⟩
      · exact le_antisymm upper (by omega)
    | cons next rest ih =>
      rw [runRows] at inside ⊢
      have hi := bound next List.mem_cons_self
      have lt := (List.pairwise_cons.mp ordered).1 _ List.mem_cons_self
      have member := inside _ List.mem_cons_self
      have cut := (cuts.bounds member).2.2.resolve_left hi.ne
      have old := (cuts.sound member (next - 1) ⟨by dsimp; omega, by dsimp; omega⟩).2
      refine ⟨rfl, lt, different, ih next (some (read lo)) (List.pairwise_cons.mp ordered).2
        (fun n hn => bound n (List.mem_cons_of_mem _ hn))
        (fun r h => inside r (List.mem_cons_of_mem _ h)) hi.le ?_⟩
      exact fun eq => ((cuts.mem_iff _).mp cut).2.2 (old.trans (Option.some.inj eq))
  exact aux 0 none _ cuts.ordered cuts.bounded (fun _ h => h) (Nat.zero_le _) (by simp)

end ChangePoints

end MemoryInterval

end SP1Clean.Semantics
