module

public import SP1Clean.FormalModel.Contracts.StockCommitmentChain

/-! # Execution coordinates in released SP1 Core proof records

The verifier carries PC, timestamp and exit code through every shard, including empty
ones. The public-values AIR also binds a marked first shard to an executing record
at clock one. The proof field array is shared with the commitment checks.
-/

public section

namespace SP1Clean.FormalModel.StockExecutionChain

variable {p : Nat}

/-- The three execution coordinates carried by Core across a shard cut. -/
structure Coordinates (F : Type) where
  /-- Three little-endian 16-bit limbs. -/
  pc : SP1Word48 F
  /-- Four big-endian limbs of widths 16, 8, 8 and 16. -/
  timestamp : SP1Timestamp F
  /-- The cumulative guest exit code. -/
  exitCode : F
  deriving DecidableEq

/-- Incoming public coordinates of a submitted record. -/
@[expose] def incoming (v : SP1PublicValues (ZMod p)) : Coordinates (ZMod p) :=
  ⟨v.pc_start, v.initial_timestamp, v.prev_exit_code⟩

/-- Outgoing public coordinates of a submitted record. -/
@[expose] def outgoing (v : SP1PublicValues (ZMod p)) : Coordinates (ZMod p) :=
  ⟨v.next_pc, v.last_timestamp, v.exit_code⟩

/-- Boot coordinates at the program entry in the verifying key. -/
@[expose] def boot (entry : SP1Word48 (ZMod p)) : Coordinates (ZMod p) := ⟨entry, #v[0,0,0,1], 0⟩

/-- Recombine the released big-endian timestamp limbs into two 24-bit field values. -/
@[expose] def clockHalves {F : Type} [Semiring F] (t : SP1Timestamp F) : F × F :=
  (t[1] + 256 * t[0], t[3] + 65536 * t[2])

/-- Fill the CPU finalizer's equality witnesses and inverses. Deferred records carry
zero initial and final timestamp inverses. -/
@[expose] def finalizeTimestamps {F : Type} [Field F] [DecidableEq F] (v : SP1PublicValues F) : SP1PublicValues F :=
  let (ih, il) := clockHalves v.initial_timestamp
  let (fh, fl) := clockHalves v.last_timestamp
  { v with is_timestamp_high_eq := if fh = ih then 1 else 0, inv_timestamp_high := (fh - ih)⁻¹
           is_timestamp_low_eq := if fl = il then 1 else 0, inv_timestamp_low := (fl - il)⁻¹
           initial_timestamp_inv := if v.is_execution_shard = 1 then (ih + il - 1)⁻¹ else 0
           last_timestamp_inv := if v.is_execution_shard = 1 then (fh + fl - 1)⁻¹ else 0 }

/-- The released is-zero gadget leaves the inverse unconstrained at zero. -/
def zeroWitness {F : Type} [Ring F] [DecidableEq F] (d flag inv : F) : Bool :=
  (flag == 0 || flag == 1) && d * inv == 1 - flag && d * flag == 0

/-- Check the two equality gadgets, their execution selector and the active shard's final
timestamp inverse. The released AIR allows any inverse on a zero difference. -/
@[expose] def timestampAir {F : Type} [Ring F] [DecidableEq F] (v : SP1PublicValues F) : Bool :=
  let (ih, il) := clockHalves v.initial_timestamp
  let (fh, fl) := clockHalves v.last_timestamp
  zeroWitness (fh - ih) v.is_timestamp_high_eq v.inv_timestamp_high &&
    zeroWitness (fl - il) v.is_timestamp_low_eq v.inv_timestamp_low &&
    (1 - v.is_execution_shard == v.is_timestamp_high_eq * v.is_timestamp_low_eq) &&
    (v.is_execution_shard * ((fh + fl - 1) * v.last_timestamp_inv - 1) == 0)

/-- Timestamp finalization satisfies the released AIR for a shard with the corresponding
execution bit and, when active, a noninitial outgoing timestamp sum. -/
theorem timestampAir_finalize {F : Type} [Field F] [DecidableEq F] (v : SP1PublicValues F)
    (selector : v.is_execution_shard = if clockHalves v.last_timestamp = clockHalves v.initial_timestamp then 0 else 1)
    (active : v.is_execution_shard = 1 → (clockHalves v.last_timestamp).1 + (clockHalves v.last_timestamp).2 - 1 ≠ 0) :
    timestampAir (finalizeTimestamps v) = true := by
  have zeroTest (x y : F) : zeroWitness (x-y) (if x = y then 1 else 0) (x-y)⁻¹ = true := by
    by_cases h : x = y <;> simp [zeroWitness,h,sub_ne_zero.mpr]
  let a := clockHalves v.initial_timestamp
  let b := clockHalves v.last_timestamp
  change v.is_execution_shard = (if b = a then 0 else 1) at selector
  change v.is_execution_shard = 1 → b.1 + b.2 - 1 ≠ 0 at active
  simp only [timestampAir,finalizeTimestamps,zeroTest,Bool.true_and]
  change ((1-v.is_execution_shard == (if b.1=a.1 then 1 else 0) * (if b.2=a.2 then 1 else 0)) &&
    (v.is_execution_shard * ((b.1+b.2-1) * (if v.is_execution_shard=1 then (b.1+b.2-1)⁻¹ else 0)-1) == 0)) = true
  by_cases hh : b.1 = a.1 <;> by_cases hl : b.2 = a.2 <;>
    simp_all [Prod.ext_iff]

/-- Per-record coordinate checks from the Core verifier and the first-shard AIR gates. -/
@[expose] def localValid (v : SP1PublicValues (ZMod p)) : Bool :=
  v.is_execution_shard == (if v.initial_timestamp = v.last_timestamp then 0 else 1) &&
    (v.is_execution_shard == 1 || v.pc_start == v.next_pc) &&
    ((v.is_execution_shard == 1 && v.prev_exit_code == 0) || v.prev_exit_code == v.exit_code) &&
    (v.is_first_execution_shard == 0 || (v.is_first_execution_shard == 1 &&
      v.is_execution_shard == 1 && v.initial_timestamp == #v[0,0,0,1] && v.prev_exit_code == 0))

/-- Check all three coordinates and the local execution gates at each submitted cut. -/
@[expose] def scan (start : Coordinates (ZMod p)) : List (SP1PublicValues (ZMod p)) → Option (Coordinates (ZMod p))
  | [] => some start
  | v :: rest => if incoming v = start ∧ localValid v then scan (outgoing v) rest else none

/-- A successful scan opens the two public endpoints and all intermediate links. -/
theorem scan_eq_some_iff (start final : Coordinates (ZMod p)) (records : List (SP1PublicValues (ZMod p))) :
    scan start records = some final ↔
      (start :: records.map outgoing = records.map incoming ++ [final]) ∧ ∀ v ∈ records, localValid v = true := by
  induction records generalizing start with
  | nil => simp [scan]
  | cons v rest ih =>
    simp only [scan, List.map_cons, List.cons_append, List.cons.injEq, List.forall_mem_cons]
    split
    next h => simp [h.1, h.2, ih]
    next h =>
      constructor
      · intro impossible; cases impossible
      · rintro ⟨⟨eq, _⟩, valid, _⟩
        exact (h ⟨eq.symm, valid⟩).elim

/-- Count marked records by position so a repeated record is counted twice. -/
@[expose] def firstCount (records : List (SP1PublicValues (ZMod p))) : Nat :=
  (records.filter fun v => v.is_first_execution_shard = 1).length

/-- Check boot, all executing and inactive records, the unique first marker, and HALT.
The released experimental build accepts a nonzero final exit code. -/
@[expose] def check (entry : SP1Word48 (ZMod p)) (experimental : Bool) (records : List (SP1PublicValues (ZMod p))) : Bool :=
  firstCount records == 1 && (scan (boot entry) records).any fun final =>
    final.pc == #v[1,0,0] && (experimental || final.exitCode == 0)

/-- Combine the Core coordinate loop, timestamp AIR and the four named zero fields. -/
@[expose] def checkRecords (entry : SP1Word48 (ZMod p)) (experimental : Bool) (records : List (SP1PublicValues (ZMod p))) : Bool :=
  check entry experimental records && records.all fun v => timestampAir v && v.empty == Vector.replicate 4 0

/-- Check commitments, declarations and execution coordinates on one decoding of the physical records. -/
@[expose] def checkProofValues [Fact p.Prime] (layout : SP1PublicValuesLayout) (entry : SP1Word48 (ZMod p))
    (experimental : Bool) (banks : Semantics.CommitmentStatement) (tapes : List (List Machine.ExecutionEvent))
    (raw : List (Array (ZMod p))) : Bool :=
  (raw.mapM (SP1PublicValues.decode? layout)).any fun records =>
    checkRecords entry experimental records && StockCommitmentChain.check banks tapes records

/-- Both openings use the same field elements from the submitted proof. -/
theorem checkProofValues_iff [Fact p.Prime] (layout : SP1PublicValuesLayout) (entry : SP1Word48 (ZMod p))
    (experimental : Bool) (banks : Semantics.CommitmentStatement) (tapes : List (List Machine.ExecutionEvent))
    (raw : List (Array (ZMod p))) :
    checkProofValues layout entry experimental banks tapes raw = true ↔ ∃ records,
      raw.mapM (SP1PublicValues.decode? layout) = some records ∧
      checkRecords entry experimental records = true ∧ StockCommitmentChain.check banks tapes records = true := by
  unfold checkProofValues
  cases raw.mapM (SP1PublicValues.decode? layout) <;> simp

end SP1Clean.FormalModel.StockExecutionChain
