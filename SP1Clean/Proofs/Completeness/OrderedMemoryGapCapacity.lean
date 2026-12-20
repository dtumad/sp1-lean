module

public import SP1Clean.Proofs.Completeness.OrderedMemoryGapBalance
import SP1Clean.Proofs.Completeness.MixedMemoryPosts

/-! # Physical capacity of the counted ordered Memory gap ledger

The original snapshot and finalizer providers visit each scheduled physical register or
RAM key once. Only x12 can be added to that inventory by the WRITE observer. The count
for RAM is bounded by the original CPU, register refresh and HINT_READ event stream.
-/

public section

open Clean

namespace SP1Clean.WriteProbe.SparseBoundary

open Air.Flat Circuit Semantics TraceGen FormalModel.Shard Machine

private theorem selected_length_le {rows : List (Terminal SP1Field)} (ram : Bool)
    (ordered : rows.Pairwise (fun a b => a.key < b.key)) (allowed : Finset ℕ)
    (inside : ∀ r ∈ rows, r.ram = ram → r.key ∈ allowed) :
    (rows.filter (fun r => r.ram == ram)).length ≤ allowed.card := by
  let kept := rows.filter (fun r => r.ram == ram)
  have sorted : (kept.map Terminal.key).SortedLT := (List.pairwise_map.mpr (ordered.filter _)).sortedLT
  have incl : (kept.map Terminal.key).toFinset ⊆ allowed := by
    intro k hk
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    have selected := List.mem_filter.mp hr
    exact inside r selected.1 (beq_iff_eq.mp selected.2)
  simpa only [List.toFinset_card_of_nodup sorted.nodup,List.length_map] using Finset.card_le_card incl

/-- The two snapshot tables use at most 32 distinct registers and one row per distinct
originally touched RAM location. Their cardinalities are independent of repeated or
long WRITE observations of the fixed snapshot. -/
theorem terminal_source_counts (s : MemorySnapshot) (stream : List MemoryHistoryAccess) (needed : Bool)
    (layout : MemoryAddressesInLayout stream) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let rows := terminals s stream (registerRequests needed) data hint
    (rows.filter (fun r => r.ram == false)).length ≤ 32 ∧
      (rows.filter (fun r => r.ram == true)).length ≤ (touchedMemoryLocations stream).length := by
  intro rows
  have ordered := terminals_ordered s stream (registerRequests needed) layout.canonical data hint
  have valid := terminals_valid s stream (registerRequests needed) layout data hint
  constructor
  · simpa only [Finset.card_range] using selected_length_le false ordered (Finset.range 32)
      (fun r hr tag => Finset.mem_range.mpr ((valid r hr).register_key tag))
  · let touched := (memoryInitialEntries stream).map MemRecordEntry.addr
    apply (selected_length_le true ordered touched.toFinset ?_).trans
    · exact touched.toFinset_card_le.trans_eq (by simp only [touched,List.length_map,memoryInitialEntries_length])
    · intro r hr tag
      have occurs := List.mem_map_of_mem (f := Terminal.key) hr
      change r.key ∈ (terminals s stream (registerRequests needed) data hint).map Terminal.key at occurs
      rw [terminals_keys s stream (registerRequests needed) layout.canonical data hint] at occurs
      rcases mem_keys.mp occurs with touched | ⟨asked,_⟩
      · exact List.mem_toFinset.mpr touched
      · have lo := ((valid r hr).ram_key tag).1
        cases needed <;> simp [registerRequests] at asked
        omega

/-- The native execution bounds pay for the genuine padded register and RAM boundary tables
without charging RAM keys for otherwise untouched WRITE words. -/
theorem terminal_native_heights {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some mixed)
    (needed : Bool) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let rows := terminals source.sail.memorySnapshot (MixedMemoryHistory.stream image source events mixed)
      (registerRequests needed) data hint
    WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == false)).length ≤ 2^5 ∧
    WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == true)).length ≤ 2^29 := by
  let stream := MixedMemoryHistory.stream image source events mixed
  have counts := terminal_source_counts source.sail.memorySnapshot stream needed
    (MixedMemoryHistory.addresses_in_layout run routed) data hint
  have registers := WitnessGeneration.demandHeight_le_pow (exponent := 5) counts.1
  have unique : (touchedMemoryLocations stream).length ≤ stream.length := by
    simpa only [touchedMemoryLocations,List.length_map] using (stream.map MemoryHistoryAccess.loc).dedup_sublist.length_le
  have total := MixedMemoryHistory.stream_length_le run routed
  change stream.length ≤ _ at total
  have writes := run.2.2.1 .writeBytes
  change _ ≤ SP1Prime - 1 at writes
  have ticks := run.2.2.1 .events
  rw [run.1.2.resources_events] at ticks
  change events.length ≤ 2^21 at ticks
  have limit : 6 * 2^21 + (SP1Prime - 1) / 8 ≤ 2^29 := by decide
  have ramHeight := WitnessGeneration.demandHeight_le_pow (exponent := 29)
    (counts.2.trans (unique.trans (total.trans (by omega))))
  exact ⟨registers,ramHeight⟩

/-- All gap occurrences, including the real terminal and every zero-weight padding
row in the three variable-height tables, fit the KoalaBear field. -/
theorem gapCost_lt {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some mixed)
    (needed : Bool) (data : ProverData SP1Field) (hint : ProverHint SP1Field)
    (openings : ℕ) (height : WitnessGeneration.demandHeight openings ≤ 2^28) :
    gapCost (terminals source.sail.memorySnapshot (MixedMemoryHistory.stream image source events mixed)
      (registerRequests needed) data hint) openings < SP1Prime := by
  obtain ⟨registers,ramHeight⟩ := terminal_native_heights run routed needed data hint
  have cost : 2^5 + 2^29 + 1 + 2^28 < SP1Prime := by decide
  unfold gapCost
  omega

end SP1Clean.WriteProbe.SparseBoundary
