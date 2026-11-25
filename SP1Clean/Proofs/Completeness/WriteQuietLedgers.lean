import SP1Clean.Proofs.Completeness.WriteQuietOpeningTable
import SP1Clean.Proofs.Completeness.WordIntervalReads

/-! # The physical fixed-source and ordered-gap reads of all quiet openings

The source provider is populated from the opening table's actual signed lookup traffic.
The ordered Memory provider receives the corresponding list of full-width rank pairs.
-/

namespace SP1Clean.WriteProbe.QuietOpening

open Circuit Air.Flat Semantics TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

private theorem different {F : Type} {a b : RawChannel F} (h : a.arity ≠ b.arity) : a ≠ b := fun eq => h (congrArg RawChannel.arity eq)

/-- All source lookups on this table are guarded unit reads of the original tagged fixed word row. -/
theorem table_source (memory : ByteMemory) (rows : List (Inputs (ZMod p))) (data : ProverData (ZMod p)) (height) :
    let ch := (source (p := p) memory).channel
    (table memory rows data height).interactionsWith ch.toRaw = (WitnessGeneration.guardedRows rows).map
      (fun r : RowInput (ZMod p) => ch.pulledIfValue r.2 ⟨r.1.1.source,1⟩) := by
  intro ch
  have gap : OrderedMemoryGap.channel.toRaw ≠ ch.toRaw := different (of_decide_eq_true rfl)
  have version : versionChannel.toRaw ≠ ch.toRaw := different (of_decide_eq_true rfl)
  rw [table_private _ _ _ _ _ (different (of_decide_eq_true rfl)),List.map_eq_flatMap]
  apply congrArg (fun f => (WitnessGeneration.guardedRows rows).flatMap f)
  funext r
  simp [privateLedger,ch,Channel.pulledValue,Channel.pulledIfValue,Channel.emittedValue] at gap version ⊢
  simp_all

/-- Each active opening requests its actual pair of original ranks. Repeated pairs and
zero-weight padding retain separate physical occurrences. -/
theorem table_gaps (memory : ByteMemory) (rows : List (Inputs (ZMod p))) (data : ProverData (ZMod p)) (height) :
    let ch := OrderedMemoryGap.channel (p := p)
    (table memory rows data height).interactionsWith ch.toRaw = (WitnessGeneration.guardedRows rows).map
      (fun r : RowInput (ZMod p) => ch.pulledIfValue r.2 (r.1.1.previous,r.1.1.current)) := by
  intro ch
  have fixed : (source memory).channel.toRaw ≠ ch.toRaw := different (of_decide_eq_true rfl)
  have version : versionChannel.toRaw ≠ ch.toRaw := different (of_decide_eq_true rfl)
  rw [table_private _ _ _ _ _ (different (of_decide_eq_true rfl)),List.map_eq_flatMap]
  apply congrArg (fun f => (WitnessGeneration.guardedRows rows).flatMap f)
  funext r
  simp [privateLedger,ch,Channel.pulledValue,Channel.pulledIfValue,Channel.emittedValue] at fixed version ⊢
  simp_all

/-- All and only the constructed versions are emitted, at their actual per-region read multiplicities. -/
theorem table_versions (memory : ByteMemory) (rows : List (Inputs (ZMod p))) (data : ProverData (ZMod p)) (height) :
    (table memory rows data height).interactionsWith versionChannel.toRaw = (WitnessGeneration.guardedRows rows).map
      (fun r : RowInput (ZMod p) => versionChannel.emittedValue (r.2 * r.1.2) r.1.1.version) := by
  have fixed : (source (p := p) memory).channel.toRaw ≠ versionChannel.toRaw := different (of_decide_eq_true rfl)
  have gap : (OrderedMemoryGap.channel (p := p)).toRaw ≠ versionChannel.toRaw := different (of_decide_eq_true rfl)
  rw [table_private _ _ _ _ _ (different (of_decide_eq_true rfl)),List.map_eq_flatMap]
  apply congrArg (fun f => (WitnessGeneration.guardedRows rows).flatMap f)
  funext r
  simp [privateLedger,Channel.pulledValue,Channel.emittedValue,fixed,gap]

/-- Count the genuine signed reads of the physical opening table on the fixed provider.
Their joint ledger balances with the exact padded width, including all zero occurrences. -/
theorem source_funded (memory : ByteMemory) (rows : List (Inputs (ZMod p)))
    (validRows : ∀ r ∈ rows, (source memory).Spec r.1.source) (data : ProverData (ZMod p)) (height) :
    let t := source (p := p) memory
    let client := table memory rows data height
    let reads := client.interactionsWith t.channel.toRaw
    ∃ ids, t.readers? reads = some ids ∧
      let fixed := t.buildMembership (WordIntervalReads.index_bound memory _) (fun i => ((ReaderCounts.counts ids)[i] : ZMod p)) data
      fixed.Constraints ∧ fixed.Guarantees ∧
        (fixed.interactionsWith t.channel.toRaw ++ reads).length = t.height + WitnessGeneration.demandHeight rows.length ∧
        LogUpBalanced (fixed.interactionsWith t.channel.toRaw ++ reads) := by
  intro t client reads
  have readers := table_source memory rows data height
  change reads = _ at readers
  obtain ⟨ids,selected,valid,guarantees,_,paid⟩ := t.fromReaders (WordIntervalReads.index_bound memory _) reads (by
    intro r used
    rw [readers] at used
    obtain ⟨row,occurs,rfl⟩ := List.mem_map.mp used
    rcases List.mem_append.mp occurs with active | pad
    · obtain ⟨input,member,rfl⟩ := List.mem_map.mp active
      exact Or.inr ⟨⟨input.1.source,1⟩,rfl,validRows input member,rfl⟩
    · obtain rfl := (List.mem_replicate.mp pad).2
      exact Or.inl rfl) data
  refine ⟨ids,selected,valid,guarantees,?_,paid⟩
  rw [List.length_append]
  apply congrArg₂ Nat.add
  · exact (congrArg List.length (t.buildMembership_interactions (WordIntervalReads.index_bound memory _)
      (fun i => ((ReaderCounts.counts ids)[i] : ZMod p)) data)).trans List.length_ofFn
  · exact (congrArg List.length readers).trans ((List.length_map ..).trans (WitnessGeneration.guardedRows_length rows))

end SP1Clean.WriteProbe.QuietOpening
