module

import ToClean.Air.IndexedReaders
public import SP1Clean.Proofs.Completeness.WriteCollectedGroups
public import SP1Clean.Proofs.Completeness.WriteCombinedBlockBalance
import SP1Clean.Proofs.Completeness.WriteFixedDataCapacity

/-! # Complete physical WRITE block balance on the native mixed timeline

Every guest read occupies one group in the shared chronological table. Private fresh words
fund tag 14. The verifier's single preallocated provider funds every public placement and
all occupied returned-hint words, including repeated hits on the same original block.
-/

public section

open Clean

namespace SP1Clean.WriteEffects.Witness
open Circuit Air.Flat Semantics Machine FormalModel.Shard TraceGen WriteAllocation

private theorem partition (full : WriteStreams) (entries : List Entry) :
    (entries.flatMap (Entry.placementGroups full)).Perm
      (entries.flatMap Entry.directGroups ++ entries.flatMap (Entry.publicGroups full)) := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons,Entry.placementGroups,List.append_assoc]
    exact (ih.append_left (e.publicGroups full) |>.append_left e.directGroups).trans
      ((List.perm_append_comm_assoc _ _ _).append_left _)

/-- All live public group requests receive genuine eligible positions of the same fixed block
source. Ignored packets retain their groups and contribute zero requests. -/
theorem native_public_indices {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) (readers : Readers)
    {entries : List Entry} (collected : native? image source events readers = some entries) :
    let full := WriteStreams.fromEndpoints source.host target.host
    let provider := blockTable (p := SP1Prime) full
    ∃ used : List (Fin provider.height),
      used.map (fun i => (provider.fixedEntry i.val).payload) = (entries.flatMap (Entry.publicGroups full)).flatMap directRequests ∧
      ∀ i ∈ used, (provider.fixedEntry i.val).eligible = 1 := by
  intro full provider
  apply ReaderCounts.assign
  intro b query
  obtain ⟨g,atGroup,atBlock⟩ := List.mem_flatMap.mp query
  have funded := (native_public_groups run readers collected g atGroup).2 b atBlock
  obtain ⟨i,same,live⟩ := (provider.spec_iff_fixedEntry b).mp funded
  exact ⟨i,live,same⟩

private instance : Hashable (StreamBlock SP1Field) := ⟨fun block => hash ((toElements block).toArray.map ZMod.val)⟩

/-- Original row indices for private guest reads, public guest reads and returned hint words. -/
abbrev BlockIndices (entries : List Entry) (source target : HostState) :=
  let provider := blockTable (p := SP1Prime) (WriteStreams.fromEndpoints source target)
  List (Fin (inputs entries).words.length) × List (Fin provider.height) × List (Fin provider.height)

/-- Index the actual enabled word rows, retaining their original physical positions. -/
private def wordIndex (words : List (Words.Row SP1Field)) :=
  let rows := words.toArray
  ReaderCounts.sourceIndex (n := words.length) (fun i => (rows[i.val]'(by simp [rows])).directGate == 1)
    (fun i => (rows[i.val]'(by simp [rows])).direct)

/-- Index the actual eligible verifier-fixed entries, sharing the decoded fixed array over both query families. -/
private def endpointIndex (provider : StaticTable SP1Field StreamBlock) :=
  let rows := Vector.ofFn (fun i : Fin provider.height => provider.fixedEntry i.val)
  ReaderCounts.sourceIndex (fun i => rows[i].eligible == 1) (fun i => rows[i].payload)

/-- Schedule every active block request at its first eligible source. Both endpoint readers
share one index; independent left and right sites each retain one use. -/
def blockIndices? (entries : List Entry) (source target : HostState) : Option (BlockIndices entries source target) := do
  let full := WriteStreams.fromEndpoints source target
  let words := (inputs entries).words
  let allocated := wordIndex words
  let fixed := endpointIndex (blockTable full)
  let direct ← ((entries.flatMap Entry.directGroups).flatMap directRequests).mapM (fun b => allocated[b]?)
  let publicReads ← ((entries.flatMap (Entry.publicGroups full)).flatMap directRequests).mapM (fun b => fixed[b]?)
  let returns ← (returnedRequests words).mapM (fun b => fixed[b]?)
  return (direct, publicReads, returns)

private theorem assign_covered {n : Nat} (gate : Fin n → SP1Field) (payload : Fin n → StreamBlock SP1Field)
    {queries : List (StreamBlock SP1Field)} {covered : List (Fin n)} (order : covered.map payload = queries)
    (positive : ∀ i ∈ covered, gate i = 1) :
    let table := ReaderCounts.sourceIndex (fun i => gate i == 1) payload
    ∃ ids, queries.mapM (fun b => table[b]?) = some ids ∧ ids.map payload = queries ∧ ∀ i ∈ ids, gate i = 1 := by
  obtain ⟨ids,made,orderOK,live⟩ := ReaderCounts.sourceIndex_assign (fun i => gate i == 1) payload queries (by
    intro b occurs
    rw [← order] at occurs
    obtain ⟨i,used,rfl⟩ := List.mem_map.mp occurs
    exact ⟨i,by simp [positive i used],rfl⟩)
  exact ⟨ids,made,orderOK,fun i used => eq_of_beq (live i used)⟩

/-- The complete word-sized WRITE stream channel balances for every admitted native shard,
using one chronological placement table, one allocation-word table and one endpoint provider.
Their original component identities, validation and full physical occurrence count are
included. The execution itself fixes the groups and totals; no block-read multiplicities,
eligible positions, or stream correctness certificate are supplied by the caller. -/
theorem native_combined_block_balance {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) (data : ProverData SP1Field)
    (readers : Readers) {entries : List Entry} (collected : native? image source events readers = some entries) :
    let full := WriteStreams.fromEndpoints source.host target.host
    let groups := entries.flatMap (Entry.placementGroups full)
    let rows := (inputs entries).words
    let provider := blockTable (p := SP1Prime) full
    ∃ (direct : List (Fin rows.length)) (publicReads returns : List (Fin provider.height))
      (hg : WitnessGeneration.demandHeight groups.length ≤ UInt64.size)
      (hw : WitnessGeneration.demandHeight (fundedWords rows direct).length ≤ UInt64.size) (hf : provider.height < UInt64.size),
      blockIndices? entries source.host target.host = some (direct, publicReads, returns) ∧
      let counts := ReaderCounts.counts (publicReads ++ returns)
      CombinedBlocksChecked source.host target.host groups.length rows.length (groupTable groups data hg)
        (Words.wordTable (fundedWords rows direct) data hw)
        (provider.buildPayload blockChannel (by intros; trivial) hf (fun i => (counts[i] : SP1Field)) data) := by
  intro full groups rows provider
  obtain ⟨⟨_,d,dp⟩,⟨_,r,rp⟩⟩ := native_block_indices run readers collected
  obtain ⟨_,p,pp⟩ := native_public_indices run readers collected
  obtain ⟨direct,directBuilt,directOrder,directOn⟩ := assign_covered _ _ d dp
  obtain ⟨publicReads,publicBuilt,publicOrder,publicOn⟩ := assign_covered _ _ p pp
  obtain ⟨returns,returnBuilt,returnOrder,returnOn⟩ := assign_covered _ _ r rp
  have builtIndices : blockIndices? entries source.host target.host = some (direct,publicReads,returns) := by
    unfold blockIndices? wordIndex endpointIndex
    simp only [Fin.getElem_fin,List.getElem_toArray,Vector.getElem_ofFn]
    simp only [Fin.getElem_fin] at directBuilt
    simp only [directBuilt,publicBuilt,returnBuilt,Bind.bind,Option.bind_some,Option.pure_def]
  obtain ⟨actual,built,_,observed,_,_,_,honest⟩ := native_inputs run readers
  cases Option.some.inj (collected.symm.trans built)
  have shape := partition full entries
  have allocated := native_direct_groups_valid run readers collected
  have publicChecked := native_public_groups run readers collected
  have groupOK (g : Group SP1Field) (inGroup : g ∈ groups) : g.Valid ∧ g.HonestCoordinates := by
    rcases List.mem_append.mp (shape.mem_iff.mp inGroup) with privateGroup | publicGroup
    · exact allocated g privateGroup
    · exact (publicChecked g publicGroup).1
  have separated := shape.flatMap_right directRequests
  rw [List.flatMap_append,← directOrder,← publicOrder] at separated
  have ticks := run.2.2.1 .ticks
  rw [run.1.2.resources_ticks] at ticks
  have amount := (WriteObservations.packets_native_bound run.1.2 observed ticks (run.2.2.1 .readBytes)).2.1
  have hg : WitnessGeneration.demandHeight groups.length ≤ UInt64.size := by
    apply (WitnessGeneration.demandHeight_le_pow (exponent := 28) _).trans (by decide)
    rw [placementGroups_length]
    exact amount.trans (by decide)
  have hw : WitnessGeneration.demandHeight rows.length ≤ UInt64.size :=
    (WitnessGeneration.demandHeight_le_pow (native_word_capacity run readers collected)).trans (show 2^29 ≤ UInt64.size by decide)
  have hf : provider.height < UInt64.size := (admissible_fixed_heights run).1.trans_lt (by decide)
  refine ⟨direct,publicReads,returns,hg,?_,hf,builtIndices,combined_block_balance _ _ groups rows direct publicReads returns hg hw hf
    groupOK honest.words separated returnOrder directOn ?_ data⟩
  · rwa [fundedWords_length]
  · intro i belongs
    exact (List.mem_append.mp belongs).elim (publicOn i) (returnOn i)

/-- At the native entry point, the chronological collector needs no prior counts for block
reads. It generates all active and padded group, allocation-word and verifier-fixed block
rows from the execution, with their complete original channel in signed balance. -/
theorem native_block_tables {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) (data : ProverData SP1Field)
    (nodes : Semantics.HintQueue.NodeRecord SP1Field → SP1Field) (words : Semantics.HintQueue.WordRecord SP1Field → SP1Field) :
    let readers : Readers := ⟨nodes,fun _ => 0,words⟩
    let full := WriteStreams.fromEndpoints source.host target.host
    let provider := blockTable (p := SP1Prime) full
    ∃ entries, native? image source events readers = some entries ∧
      let groups := entries.flatMap (Entry.placementGroups full)
      let rows := (inputs entries).words
      ∃ (direct : List (Fin rows.length)) (publicReads returns : List (Fin provider.height))
        (hg : WitnessGeneration.demandHeight groups.length ≤ UInt64.size)
        (hw : WitnessGeneration.demandHeight (fundedWords rows direct).length ≤ UInt64.size) (hf : provider.height < UInt64.size),
        blockIndices? entries source.host target.host = some (direct, publicReads, returns) ∧
        CombinedBlocksChecked source.host target.host groups.length rows.length (groupTable groups data hg)
          (Words.wordTable (fundedWords rows direct) data hw)
          (provider.buildPayload blockChannel (by intros; trivial) hf (fun i => ((ReaderCounts.counts (publicReads ++ returns))[i] : SP1Field)) data) := by
  intro readers full provider
  obtain ⟨entries,collected,_,_⟩ := native_inputs run readers
  exact ⟨entries,collected,native_combined_block_balance run data readers collected⟩

end SP1Clean.WriteEffects.Witness
