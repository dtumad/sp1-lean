module

public import SP1Clean.Proofs.Completeness.OrderedMemoryGapTables
public import SP1Clean.Proofs.Completeness.WriteQuietLedgers
import ToClean.Air.GuardedLedger

/-! # Closing both physical sides of quiet-opening gap reads

The left side consists of the counted original register, RAM and terminal tables. The right
side is the actual guarded quiet-opening table. Each compiled opening consumes one full gap
irrespective of how many word reads its separate version output funds.
-/

public section

namespace SP1Clean.WriteProbe.SparseBoundary

open Circuit Air.Flat Semantics Soundness OrderedMemoryGapProviders

variable {p : ℕ} [Fact p.Prime] [Fact (2^25 < p)]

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

/-- Every installed counted source row satisfies its complete local circuit contract. -/
theorem gapTables_valid (s : MemorySnapshot) (rows : List (Terminal (ZMod p)))
    (ordered : rows.Pairwise (fun a b => a.key < b.key)) (valid : ∀ r ∈ rows,r.Valid)
    (data : ProverData (ZMod p)) (fits) (openings : List (QuietOpening.Inputs (ZMod p))) :
    ∀ t ∈ gapTables s rows data fits openings, t.Constraints ∧ t.Guarantees := by
  intro t used
  simp only [gapTables,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact fundedInitial_valid s false rows data (fits false) _ ordered valid
  · exact fundedInitial_valid s true rows data (fits true) _ ordered valid
  · exact fundedTerminal_valid s rows data _ (fun r inside => (valid r inside).key_lt)

/-- Both physical ledgers balance at every eight-limb payload, using the tally computed
from the actual opening list and the terminal even when no RAM row was scheduled. -/
theorem gapTables_balanced (s : MemorySnapshot) (rows : List (Terminal (ZMod p)))
    (ordered : rows.Pairwise (fun a b => a.key < b.key)) (bounded : ∀ r ∈ rows, r.key < 2^48)
    (data : ProverData (ZMod p)) (fits) (openings : List (QuietOpening.Inputs (ZMod p))) (height)
    (real : ∀ r ∈ openings, Word.isU64 r.1.previous ∧ Word.isU64 r.1.current ∧
      HasEdge 0 rows (r.1.previous.toNat,r.1.current.toNat)) :
    LogUpBalanced ((gapTables s rows data fits openings).flatMap (·.interactionsWith (OrderedMemoryGap.channel (p := p)).toRaw) ++
      (QuietOpening.table s.memory openings data height).interactionsWith (OrderedMemoryGap.channel (p := p)).toRaw) := by
  let edges := (sourceEdges 0 rows).map (encodeGap (p := p))
  let reads := openingEdges openings
  have covered (e) (used : e ∈ reads) : e ∈ edges := by
    obtain ⟨r,inside,rfl⟩ := List.mem_map.mp used
    obtain ⟨lo,hi,found⟩ := real r inside
    exact encoded_edge_mem rows bounded _ lo hi found
  have funds := ReaderCounts.unique_balanced (Row := ProvablePair Word Word) (OrderedMemoryGap.channel (p := p)) edges reads
    (encoded_edges_unique rows ordered bounded) covered
  intro msg
  have consumer := WitnessGeneration.guarded_pull_sum (OrderedMemoryGap.channel (p := p)) openings
    (fun r => (r.1.previous,r.1.current)) msg
  rw [QuietOpening.table_gaps]
  simp only [gapTables, List.flatMap_cons,List.flatMap_nil,List.append_nil,
    balanceOf_append,fundedInitial_sum,fundedTerminal_ledger,consumer]
  have total := funds msg
  simp only [edges,sourceEdges,List.map_append,List.map_cons,List.map_nil,
    balanceOf_append,reads,count,openingEdges,add_assoc] at total ⊢
  exact total

/-- Exact physical cost on this channel. The three demand heights are respectively
for registers, RAM and quiet openings; the sole terminal contributes one more occurrence. -/
@[expose] def gapCost {F : Type} (rows : List (Terminal F)) (openings : ℕ) : ℕ :=
  WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == false)).length +
    WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == true)).length + 1 +
    WitnessGeneration.demandHeight openings

/-- The physical occurrence bound uses exact scheduled heights and counts every padding row. -/
theorem gapTables_cost (s : MemorySnapshot) (rows : List (Terminal (ZMod p)))
    (data : ProverData (ZMod p)) (fits) (openings : List (QuietOpening.Inputs (ZMod p))) (height) :
    (((gapTables s rows data fits openings).flatMap (·.interactionsWith (OrderedMemoryGap.channel (p := p)).toRaw)) ++
      (QuietOpening.table s.memory openings data height).interactionsWith (OrderedMemoryGap.channel (p := p)).toRaw).length =
      gapCost rows openings.length := by
  have initial (ram : Bool) :
      ((fundedInitial s ram rows data (fits ram) (openingEdges openings)).interactionsWith (OrderedMemoryGap.channel (p := p)).toRaw).length =
        WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == ram)).length := by
    rw [fundedInitial,fundedTable_ledger,List.length_map,initialTable_length]
  simp only [gapTables,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
    initial,fundedTerminal_ledger,List.length_cons,List.length_nil,QuietOpening.table_gaps,
    List.length_map,WitnessGeneration.guardedRows_length,gapCost,Nat.add_assoc,Nat.zero_add]

end SP1Clean.WriteProbe.SparseBoundary
