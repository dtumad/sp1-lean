module

public import SP1Clean.Semantics.Memory.MemorySupport
public import SP1Clean.Semantics.Memory.ConstantIntervals

/-! # Maximal constant-byte runs of bounded sparse memory

Only a nonzero byte or its immediate successor can begin a new run. Sort the finite set of
actual value changes and emit one half-open row between consecutive boundaries. This represents
the complete address space, including zero-filled gaps, without visiting every address.
-/

@[expose] public section

namespace SP1Clean.Semantics

namespace ByteMemory

private theorem outside (memory : ByteMemory) (limit : ℕ) : ∀ n < limit, n ∉ memory.supportBelow limit → memory.read n = 0 := by
  intro n below absent
  by_contra live
  exact absent ((mem_supportBelow ..).mpr ⟨below,live⟩)

private def cuts (memory : ByteMemory) (limit : ℕ) : MemoryInterval.ChangePoints memory.read limit :=
  .ofSupport memory.read limit (memory.supportBelow limit) (outside memory limit)

/-- All interior byte addresses with a different value from their immediate predecessor. -/
@[no_expose] def changePoints (memory : ByteMemory) (limit : ℕ) : Finset ℕ := (cuts memory limit).points

@[simp] theorem mem_changePoints (memory : ByteMemory) (limit address : ℕ) :
    address ∈ memory.changePoints limit ↔
      0 < address ∧ address < limit ∧ memory.read (address - 1) ≠ memory.read address :=
  (cuts memory limit).mem_iff address

/-- One live byte contributes at most two potential run boundaries. -/
theorem changePoints_card_le (memory : ByteMemory) (limit : ℕ) :
    (memory.changePoints limit).card ≤ 2 * (memory.supportBelow limit).card :=
  MemoryInterval.ChangePoints.ofSupport_card memory.read limit _ (outside memory limit)

/-- The canonical nonempty maximal byte runs, ordered by increasing address. -/
@[no_expose] def intervals (memory : ByteMemory) (limit : ℕ) : List MemoryInterval := (memory.cuts limit).rows

/-- Canonical intervals start at zero and form an ordered partition without redundant cuts. -/
theorem intervals_partition (memory : ByteMemory) (limit : ℕ) :
    MemoryInterval.Partition limit 0 none (memory.intervals limit) :=
  (memory.cuts limit).partition

/-- The value and two consecutive boundaries determine a complete byte-provider row. -/
theorem mem_intervals_iff (memory : ByteMemory) (limit : Nat) (r : MemoryInterval) :
    r ∈ memory.intervals limit ↔ r.lower < r.upper ∧ r.upper ≤ limit ∧ r.value = memory.read r.lower ∧
      (r.lower = 0 ∨ r.lower ∈ memory.changePoints limit) ∧ (r.upper = limit ∨ r.upper ∈ memory.changePoints limit) ∧
      ∀ a ∈ memory.changePoints limit, ¬ (r.lower < a ∧ a < r.upper) :=
  (memory.cuts limit).mem_rows_iff r

/-- Two snapshots that agree throughout the address window generate identical ordered rows,
including all zero-filled gaps. -/
theorem intervals_congr {left right : ByteMemory} {limit : ℕ}
    (same : left.agreesBelow right limit = true) : left.intervals limit = right.intervals limit :=
  (left.cuts limit).congr (right.cuts limit) ((agreesBelow_iff left right limit).mp same)

/-- Every bounded address belongs to exactly one row. -/
theorem intervals_count (memory : ByteMemory) (limit query : ℕ) :
    (memory.intervals limit).countP (fun interval => decide (interval.Contains query)) =
      if query < limit then 1 else 0 :=
  (memory.cuts limit).count query

/-- The row count is exactly one per maximal run in a nonempty address window. -/
theorem intervals_length (memory : ByteMemory) (limit : ℕ) :
    (memory.intervals limit).length = (memory.changePoints limit).card + if 0 < limit then 1 else 0 :=
  (memory.cuts limit).length

/-- The sparse support bounds the number of runs even when every live byte is isolated. -/
theorem intervals_length_le (memory : ByteMemory) (limit : ℕ) :
    (memory.intervals limit).length ≤ 2 * (memory.supportBelow limit).card + 1 := by
  rw [intervals_length]
  have := memory.changePoints_card_le limit
  split <;> omega

/-- Any complete list of sound constant-byte intervals has at least as many rows as
the canonical list. Each actual change forces a distinct lower endpoint. -/
theorem intervals_length_minimal (memory : ByteMemory) (limit : ℕ) (rows : List MemoryInterval)
    (cover : ∀ address < limit, ∃ row ∈ rows, row.Contains address)
    (sound : ∀ row ∈ rows, ∀ address, row.Contains address → memory.read address = row.value) :
    (memory.intervals limit).length ≤ rows.length :=
  (memory.cuts limit).minimal rows cover sound

/-- Each fixed row covers a nonempty part of the bounded address space. -/
theorem intervals_nonempty (memory : ByteMemory) (limit : ℕ) (row : MemoryInterval)
    (member : row ∈ memory.intervals limit) : row.lower < row.upper ∧ row.upper ≤ limit :=
  let h := (memory.cuts limit).bounds member
  ⟨h.1, h.2.1⟩

theorem intervals_bounds (memory : ByteMemory) (limit : ℕ) (row : MemoryInterval)
    (member : row ∈ memory.intervals limit) : row.lower ≤ row.upper ∧ row.upper ≤ limit :=
  (intervals_nonempty memory limit row member).imp_left Nat.le_of_lt

/-- The original byte is constant throughout every emitted row. -/
theorem intervals_sound (memory : ByteMemory) (limit : ℕ) (row : MemoryInterval)
    (member : row ∈ memory.intervals limit) (query : ℕ) (inside : row.Contains query) :
    query < limit ∧ memory.read query = row.value :=
  (memory.cuts limit).sound member query inside

/-- An in-range byte has its own authenticated fixed row. -/
theorem intervals_complete (memory : ByteMemory) (limit query : ℕ) (inside : query < limit) :
    ∃ interval ∈ memory.intervals limit, interval.Contains query :=
  (memory.cuts limit).covers inside

/-- A zero run ends either at the public limit or at a live byte. -/
theorem intervals_zero_upper (memory : ByteMemory) (limit : ℕ) (row : MemoryInterval)
    (member : row ∈ memory.intervals limit) (zero : row.value = 0) :
    row.upper = limit ∨ row.upper ∈ memory.supportBelow limit := by
  obtain ⟨lo, _, upper⟩ := (memory.cuts limit).bounds member
  refine upper.imp_right (fun h => ?_)
  have change := (mem_changePoints ..).mp h
  have prev := (memory.intervals_sound limit row member (row.upper - 1) ⟨by omega, by omega⟩).2
  exact (mem_supportBelow ..).mpr ⟨change.2.1, fun e => change.2.2 (prev.trans (zero.trans e.symm))⟩

/-- Finite interval lookup characterizes the memory function exactly. -/
theorem intervals_iff (memory : ByteMemory) (limit query : ℕ) (value : BitVec 8) :
    (∃ interval ∈ memory.intervals limit, interval.Contains query ∧ interval.value = value) ↔
      query < limit ∧ memory.read query = value := by
  constructor
  · rintro ⟨interval, member, inside, rfl⟩
    exact memory.intervals_sound limit interval member query inside
  · rintro ⟨inside, valueEq⟩
    obtain ⟨interval, member, contains⟩ := memory.intervals_complete limit query inside
    exact ⟨interval, member, contains,
      (memory.intervals_sound limit interval member query contains).2.symm.trans valueEq⟩

/-- Executable lookup-row selection for the witness compiler. -/
def intervalAt? (memory : ByteMemory) (limit query : ℕ) : Option MemoryInterval :=
  (memory.intervals limit).find? (fun interval => decide (interval.Contains query))

theorem intervalAt?_sound (memory : ByteMemory) (limit query : ℕ) (interval : MemoryInterval)
    (found : memory.intervalAt? limit query = some interval) :
    interval ∈ memory.intervals limit ∧ interval.Contains query ∧
      query < limit ∧ memory.read query = interval.value := by
  have member := List.mem_of_find?_eq_some found
  have contains : interval.Contains query := by simpa using List.find?_some found
  exact ⟨member, contains, memory.intervals_sound limit interval member query contains⟩

/-- The executable selector succeeds exactly on the semantic address window. -/
theorem intervalAt?_isSome_iff (memory : ByteMemory) (limit query : ℕ) :
    (memory.intervalAt? limit query).isSome = true ↔ query < limit := by
  constructor
  · intro present
    obtain ⟨interval, found⟩ := Option.isSome_iff_exists.mp present
    exact (memory.intervalAt?_sound limit query interval found).2.2.1
  · intro inside
    obtain ⟨interval, member, contains⟩ := memory.intervals_complete limit query inside
    cases found : memory.intervalAt? limit query with
    | none =>
        have := List.find?_eq_none.mp found interval member
        simp [contains] at this
    | some interval => rfl

end ByteMemory

end SP1Clean.Semantics
