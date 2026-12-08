import SP1Clean.FormalModel.Contracts.StockCommitmentChain

/-! # Execution coordinates in released SP1 Core proof records

The verifier carries PC, timestamp and exit code through every shard, including empty
ones. The public-values AIR also binds a marked first shard to an executing record
at clock one. The proof field array is shared with the commitment checks.
-/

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
def incoming (v : SP1PublicValues (ZMod p)) : Coordinates (ZMod p) :=
  ⟨v.pc_start, v.initial_timestamp, v.prev_exit_code⟩

/-- Outgoing public coordinates of a submitted record. -/
def outgoing (v : SP1PublicValues (ZMod p)) : Coordinates (ZMod p) :=
  ⟨v.next_pc, v.last_timestamp, v.exit_code⟩

/-- Boot coordinates at the program entry in the verifying key. -/
def boot (entry : SP1Word48 (ZMod p)) : Coordinates (ZMod p) := ⟨entry, #v[0,0,0,1], 0⟩

/-- Per-record coordinate checks from the Core verifier and the first-shard AIR gates. -/
def localValid (v : SP1PublicValues (ZMod p)) : Bool :=
  v.is_execution_shard == (if v.initial_timestamp = v.last_timestamp then 0 else 1) &&
    (v.is_execution_shard == 1 || v.pc_start == v.next_pc) &&
    ((v.is_execution_shard == 1 && v.prev_exit_code == 0) || v.prev_exit_code == v.exit_code) &&
    (v.is_first_execution_shard == 0 || (v.is_first_execution_shard == 1 &&
      v.is_execution_shard == 1 && v.initial_timestamp == #v[0,0,0,1] && v.prev_exit_code == 0))

/-- Check all three coordinates and the local execution gates at each submitted cut. -/
def scan (start : Coordinates (ZMod p)) : List (SP1PublicValues (ZMod p)) → Option (Coordinates (ZMod p))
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
def firstCount (records : List (SP1PublicValues (ZMod p))) : Nat :=
  (records.filter fun v => v.is_first_execution_shard = 1).length

/-- Check boot, all executing and inactive records, the unique first marker, and HALT.
The released experimental build accepts a nonzero final exit code. -/
def check (entry : SP1Word48 (ZMod p)) (experimental : Bool) (records : List (SP1PublicValues (ZMod p))) : Bool :=
  firstCount records == 1 && (scan (boot entry) records).any fun final =>
    final.pc == #v[1,0,0] && (experimental || final.exitCode == 0)

/-- Check commitments, declarations and execution coordinates on one decoding of the physical records. -/
def checkProofValues [Fact p.Prime] (layout : SP1PublicValuesLayout) (entry : SP1Word48 (ZMod p))
    (experimental : Bool) (banks : Semantics.CommitmentStatement) (tapes : List (List Machine.ExecutionEvent))
    (raw : List (Array (ZMod p))) : Bool :=
  (raw.mapM (SP1PublicValues.decode? layout)).any fun records =>
    check entry experimental records && StockCommitmentChain.check banks tapes records

/-- Both openings use the same field elements from the submitted proof. -/
theorem checkProofValues_iff [Fact p.Prime] (layout : SP1PublicValuesLayout) (entry : SP1Word48 (ZMod p))
    (experimental : Bool) (banks : Semantics.CommitmentStatement) (tapes : List (List Machine.ExecutionEvent))
    (raw : List (Array (ZMod p))) :
    checkProofValues layout entry experimental banks tapes raw = true ↔ ∃ records,
      raw.mapM (SP1PublicValues.decode? layout) = some records ∧
      check entry experimental records = true ∧ StockCommitmentChain.check banks tapes records = true := by
  unfold checkProofValues
  cases raw.mapM (SP1PublicValues.decode? layout) <;> simp

end SP1Clean.FormalModel.StockExecutionChain
