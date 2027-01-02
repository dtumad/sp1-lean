module

public import SP1Clean.Native.Operations.WriteQuietOpening
public import SP1Clean.Proofs.Completeness.OrderedMemoryGapSources
public import SP1Clean.Proofs.Completeness.OrderedMemoryGapFunding
import ToClean.Air.GuardedLedger

/-! # Exact gap weights of the three canonical source tables

The previous and current words come from the same typed inputs as the original Memory
walk. Padding and every unread edge stay in the physical tables. Their zero contributions
drop out only when computing the signed total at an individual message.
-/

public section

open Clean hiding Table

namespace SP1Clean.WriteProbe.SparseBoundary

open Circuit Air.Flat Semantics Soundness OrderedMemoryGapProviders

variable {p : ℕ} [Fact p.Prime] [Fact (2^25 < p)]

/-- Physical source component selected by the RAM flag. -/
@[expose] def sourceId : Bool → SnapshotMemoryEnsemble.TableId
  | false => .registers
  | true => .ram

/-- Widen the canonical register or RAM initializer, preserving every scheduled row. -/
def fundedInitial (s : MemorySnapshot) (ram : Bool) (rows : List (Terminal (ZMod p)))
    (data : ProverData (ZMod p))
    (fit : WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == ram)).length ≤ UInt64.size)
    (reads : List (Edge (ZMod p))) : Table (ZMod p) :=
  fundedTable s (sourceId ram) (initialTable s ram rows data fit) (by cases ram <;> rfl) reads

/-- Widen the canonical one-row terminal, including for an empty inventory. -/
def fundedTerminal (s : MemorySnapshot) (rows : List (Terminal (ZMod p)))
    (data : ProverData (ZMod p)) (reads : List (Edge (ZMod p))) : Table (ZMod p) :=
  fundedTable s .terminal (terminalTable SnapshotMemoryEnsemble.channelName (by decide) rows data) rfl reads

theorem fundedInitial_component (s : MemorySnapshot) (ram : Bool) (rows : List (Terminal (ZMod p)))
    (data : ProverData (ZMod p))
    (fit : WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == ram)).length ≤ UInt64.size)
    (reads : List (Edge (ZMod p))) :
    (fundedInitial s ram rows data fit reads).component = OrderedMemoryGapProviders.component s (sourceId ram) := by
  apply fundedTable_component

theorem fundedTerminal_component (s : MemorySnapshot) (rows : List (Terminal (ZMod p)))
    (data : ProverData (ZMod p)) (reads : List (Edge (ZMod p))) :
    (fundedTerminal s rows data reads).component = OrderedMemoryGapProviders.component s .terminal := by
  apply fundedTable_component

/-- Funding the gap witnesses preserves the full ordered initializer ledger on every other channel. -/
theorem fundedInitial_preserves (s : MemorySnapshot) (ram : Bool) (rows : List (Terminal (ZMod p)))
    (data : ProverData (ZMod p))
    (fit : WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == ram)).length ≤ UInt64.size)
    (reads : List (Edge (ZMod p)))
    (ch : RawChannel (ZMod p)) (different : ch ≠ OrderedMemoryGap.channel.toRaw) :
    (fundedInitial s ram rows data fit reads).interactionsWith ch = (initialTable s ram rows data fit).interactionsWith ch := by
  apply fundedTable_preserves
  exact different

theorem fundedTerminal_preserves (s : MemorySnapshot) (rows : List (Terminal (ZMod p)))
    (data : ProverData (ZMod p)) (reads : List (Edge (ZMod p)))
    (ch : RawChannel (ZMod p)) (different : ch ≠ OrderedMemoryGap.channel.toRaw) :
    (fundedTerminal s rows data reads).interactionsWith ch =
      (terminalTable SnapshotMemoryEnsemble.channelName (by decide) rows data).interactionsWith ch := by
  apply fundedTable_preserves
  exact different

/-- A single gap request per physical active opening. Repeated endpoint pairs are retained. -/
@[expose] def openingEdges (openings : List (QuietOpening.Inputs (ZMod p))) :
    List (Word (ZMod p) × Word (ZMod p)) := openings.map (fun r => (r.1.previous,r.1.current))

/-- The first three registered source tables, in physical order. -/
@[expose] def gapTables (s : MemorySnapshot) (rows : List (Terminal (ZMod p))) (data : ProverData (ZMod p))
    (fits : ∀ ram : Bool, WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == ram)).length ≤ UInt64.size)
    (openings : List (QuietOpening.Inputs (ZMod p))) : List (Table (ZMod p)) :=
  let reads := openingEdges openings
  [fundedInitial s false rows data (fits false) reads, fundedInitial s true rows data (fits true) reads,
    fundedTerminal s rows data reads]

/-- Reader counts do not change the order supplied by the source snapshot inventory. -/
theorem gapTables_components (s : MemorySnapshot) (rows : List (Terminal (ZMod p))) (data : ProverData (ZMod p))
    (fits : ∀ ram : Bool, WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == ram)).length ≤ UInt64.size)
    (openings : List (QuietOpening.Inputs (ZMod p))) :
    (gapTables s rows data fits openings).map Table.component =
      (SnapshotMemoryEnsemble.inventory (p := p) s).tableIds.map (OrderedMemoryGapProviders.component (p := p) s) := by
  simp only [gapTables, List.map_cons, List.map_nil, fundedInitial_component, fundedTerminal_component]
  rfl

/-- Widening the two initialized memories adds no rows. The terminal still occupies one row. -/
theorem gapTables_heights (s : MemorySnapshot) (rows : List (Terminal (ZMod p))) (data : ProverData (ZMod p))
    (fits : ∀ ram : Bool, WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == ram)).length ≤ UInt64.size)
    (openings : List (QuietOpening.Inputs (ZMod p))) :
    (gapTables s rows data fits openings).map Table.length =
      [WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == false)).length,
       WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == true)).length, 1] := by
  simp only [gapTables, List.map_cons, List.map_nil, fundedInitial, fundedTerminal, fundedTable_length, initialTable_length]
  erw [fundedTable_length]
  rfl

/-- Widening the initializer preserves one gap occurrence per physical row. -/
theorem fundedInitial_length (s : MemorySnapshot) (ram : Bool) (rows : List (Terminal (ZMod p)))
    (data : ProverData (ZMod p)) (fit) (reads : List (Edge (ZMod p))) :
    ((fundedInitial s ram rows data fit reads).interactionsWith
      (OrderedMemoryGap.channel (p := p)).toRaw).length =
      WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == ram)).length := by
  rw [fundedInitial, fundedTable_ledger, List.length_map, initialTable_length]

private def fromInput {Payload : TypeMap} (i : OrderedMemoryProvider.Inputs Payload (ZMod p)) :
    Edge (ZMod p) := (i.link.previous,i.link.current)

private theorem initial_ledger (s : MemorySnapshot) (ram : Bool) (rows : List (Terminal (ZMod p)))
    (data : ProverData (ZMod p)) (fit) (reads : List (Edge (ZMod p))) :
    (fundedInitial s ram rows data fit reads).interactionsWith (OrderedMemoryGap.channel (p := p)).toRaw =
      (WitnessGeneration.guardedRows (F := ZMod p) (orderedInputs ram (initialInput s ram) 0 rows)).map
        (fun r => (OrderedMemoryGap.channel (p := p)).pushedIfValue (r.2 * (count reads (fromInput r.1) : ZMod p)) (fromInput r.1)) := by
  cases ram with
  | false => exact fundedInputs s .registers _ data _ (fun _ => trivial) reads
  | true => exact fundedInputs s .ram _ data _ (fun _ => trivial) reads

private theorem map_inputs {I J T : Type} (ram : Bool) (f : I → J) (g : ℕ → Terminal T → I)
    (prev : ℕ) (rows : List (Terminal T)) :
    (orderedInputs ram g prev rows).map f = orderedInputs ram (fun prev r => f (g prev r)) prev rows := by
  induction rows generalizing prev with
  | nil => rfl
  | cons r rs ih =>
    simp only [orderedInputs]
    split <;> simp only [List.map_cons,ih]

/-- Actual source pushes reduce at each message to its counted active ordered edges. -/
theorem fundedInitial_sum (s : MemorySnapshot) (ram : Bool) (rows : List (Terminal (ZMod p)))
    (data : ProverData (ZMod p)) (fit) (reads : List (Edge (ZMod p))) (msg : Array (ZMod p)) :
    balanceOf ((fundedInitial s ram rows data fit reads).interactionsWith (OrderedMemoryGap.channel (p := p)).toRaw) msg =
      balanceOf (((orderedInputs ram (fun prev r => (prev,r.key+1)) 0 rows).map encodeGap).map
        (fun e => (OrderedMemoryGap.channel (p := p)).pushedIfValue (count reads e : ZMod p) e)) msg := by
  rw [initial_ledger,WitnessGeneration.guarded_emit_sum (OrderedMemoryGap.channel (p := p)) _ (fun i => (count reads (fromInput i) : ZMod p)) fromInput]
  apply congrArg (balanceOf · msg)
  rw [List.map_map,map_inputs,map_inputs]
  cases ram <;> rfl

omit [Fact (2^25 < p)] in
private theorem cursor_end : cursor (p := p) (2^48+1) = OrderedMemoryEnsemble.endKey := by
  norm_num [cursor,Word.ofBitVec64_eq_limbs,OrderedMemoryEnsemble.endKey]

/-- The single terminal emits the exact reader tally for the true closing gap. -/
theorem fundedTerminal_ledger (s : MemorySnapshot) (rows : List (Terminal (ZMod p)))
    (data : ProverData (ZMod p)) (reads : List (Edge (ZMod p))) :
    let e := encodeGap (p := p) (lastCursor 0 rows,2^48+1)
    (fundedTerminal s rows data reads).interactionsWith (OrderedMemoryGap.channel (p := p)).toRaw =
      [(OrderedMemoryGap.channel (p := p)).pushedIfValue (count reads e : ZMod p) e] := by
  intro e
  have h := fundedInputs s .terminal [OrderedBoundaryEnd.populate (cursor (lastCursor 0 rows)) OrderedMemoryEnsemble.endKey]
    data (by change 1 ≤ UInt64.size; decide) (fun _ => trivial) reads
  refine h.trans ?_
  change [(OrderedMemoryGap.channel (p := p)).pushedIfValue (1 * (count reads (cursor (lastCursor 0 rows),OrderedMemoryEnsemble.endKey) : ZMod p))
    (cursor (lastCursor 0 rows),OrderedMemoryEnsemble.endKey)] = _
  simp only [e,encodeGap,cursor_end,one_mul]

/-- Count funding preserves the full local checks on both original initializer tables. -/
theorem fundedInitial_valid (s : MemorySnapshot) (ram : Bool) (rows : List (Terminal (ZMod p)))
    (data : ProverData (ZMod p)) (fit) (reads : List (Edge (ZMod p)))
    (ordered : rows.Pairwise (fun a b => a.key < b.key)) (valid : ∀ r ∈ rows, r.Valid) :
    let t := fundedInitial s ram rows data fit reads
    t.Constraints ∧ t.Guarantees := by
  cases ram with
  | false =>
    exact fundedInputs_valid s .registers _ data _ (fun _ => trivial)
      (initialInputs_valid s false rows _ _ ordered valid) reads
  | true =>
    exact fundedInputs_valid s .ram _ data _ (fun _ => trivial)
      (initialInputs_valid s true rows _ _ ordered valid) reads

/-- Any number of terminal-gap readers is compatible with the true canonical final row. -/
theorem fundedTerminal_valid (s : MemorySnapshot) (rows : List (Terminal (ZMod p)))
    (data : ProverData (ZMod p)) (reads : List (Edge (ZMod p))) (bounded : ∀ r ∈ rows,r.key < 2^48) :
    let t := fundedTerminal s rows data reads
    t.Constraints ∧ t.Guarantees := by
  apply fundedInputs_valid s .terminal _ data (by change 1 ≤ UInt64.size; decide) (fun _ => trivial) _ reads
  intro input mem
  obtain rfl := List.mem_singleton.mp mem
  exact terminalInput_valid _ rows bounded _ _

end SP1Clean.WriteProbe.SparseBoundary
