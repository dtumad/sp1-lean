module

public import SP1Clean.Export.SpatialReadProjection
import ToClean.Air.TableEvaluation

/-! # Authenticating the fixed source of arbitrary quiet-opening rows

The verifier fixes the aligned-word intervals at slot 119. Its balanced membership channel
on the original 120-table projection supplies the interval used by every active opening
at slot 118 of the accepted 123-table witness.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness TraceGen WriteProbe
private abbrev words (ctx : InstalledAssembly.Context) := QuietOpening.source (p := SP1Prime) ctx.source.sail.memory
variable {ctx : InstalledAssembly.Context}

/-- Decode the two opening inputs and activity bit from an arbitrary physical row. -/
@[expose] def openingInput (row : Array SP1Field) : QuietOpening.RowInput SP1Field :=
  valueFromOffset QuietOpening.RowInput 0 (Environment.fromArray row (.empty SP1Field))

private theorem fixed_sources (ctx : InstalledAssembly.Context) (c : Component SP1Field) (listed : c ∈ (assembly ctx).tables) :
    c = (words ctx).component (WordIntervalReads.index_bound ctx.source.sail.memory _) ∨
      (words ctx).channel.toRaw ∉ c.circuit.channelsWithRequirements := by
  rw [(appended ctx).tables] at listed
  rcases List.mem_append.mp listed with old | new
  · exact Or.inr (fun used => word_channel_absent ctx ((OrderedGaps.assembly ctx).tables_channels _ old (List.mem_append_right _ used)))
  · rcases List.mem_cons.mp new with rfl | fixed
    · right
      change (words ctx).channel.toRaw ∉ [versionChannel.toRaw]
      intro used
      exact (ne_of_apply_ne RawChannel.arity (of_decide_eq_true rfl)) (List.mem_singleton.mp used)
    · exact Or.inl (List.mem_singleton.mp fixed)

private theorem word_guarantees (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (balance : w.Balanced .logUp) :
    let projected := projectSpatial ctx w
    ((spatialOpening ctx).table projected).ChannelGuarantees (words ctx).channel.toRaw := by
  intro projected
  let ch := (words ctx).channel.toRaw
  have reg : ch ∈ (assembly ctx).channels := List.mem_cons_self
  have fullReg : ch ∈ (withCumulativeResources ctx).channels := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ reg))
  have signed : projected.BalancedChannel ch := by
    change BalancedInteractions (projected.interactionsWith ch)
    rw [show projected.interactionsWith ch = _ from projectSpatial_ledger ctx w ch reg]
    exact w.balancedChannels_of_balanced fit balance ch fullReg
  have verified : (assembly ctx).VerifierChannelRequirements projected.data ch := by
    apply Ensemble.verifierChannelRequirements_of_not_mem
    intro used
    exact word_channel_absent ctx ((OrderedGaps.assembly ctx).verifier_channels (List.mem_append_right _ used))
  exact ((words ctx).guarantees_of_balance (WordIntervalReads.index_bound ctx.source.sail.memory _) projected
    (projectSpatial_constraints ctx w checked) signed verified (fixed_sources ctx)).2 _ ((spatialOpening ctx).table_mem projected)

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly withEventCounter withCumulativeResources

/-- An active row in the physical opening table satisfies the clipping circuit, and the
original fixed word table contains its exact encoded source. No row-generation hypothesis is needed. -/
theorem opening_source_spec (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (balance : w.Balanced .logUp) (row : Array SP1Field)
    (found : row ∈ ((openingSlot ctx).table w).table) (active : (openingInput row).2 = 1) :
    let r := (openingInput row).1.1
    (QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).Spec r.source ∧ QuietRange.Spec r := by
  let projected := projectSpatial ctx w
  let t := (spatialOpening ctx).table projected
  let c := QuietOpening.component (p := SP1Prime) ctx.source.sail.memory
  let env := t.environment row
  have same : t.component = c := (spatialOpening ctx).table_component projected
  have member : row ∈ t.table := (opening_rows ctx w).symm ▸ found
  have constraints : c.operations.ConstraintsHold env := same ▸
    (projectSpatial_constraints ctx w checked _ ((spatialOpening ctx).table_mem projected) _ member)
  have wordsOK : Operations.ChannelGuarantees (words ctx).channel.toRaw env c.operations := by
    rw [← same]
    exact word_guarantees w checked fit balance row member
  have channelOK : c.operations.FullGuarantees env := by
    rw [Operations.guarantees_iff _ _ _ (c.inChannelsOrGuarantees env)]
    intro ch used
    change ch ∈ [(words ctx).channel.toRaw,OrderedMemoryGap.channel.toRaw] at used
    rcases List.mem_cons.mp used with rfl | tail
    · exact wordsOK
    · obtain rfl := List.mem_singleton.mp tail
      exact Operations.channelGuarantees_of_trivial _ (by simp [OrderedMemoryGap.channel,Channel.toRaw]) _ _
  have facts := (Component.weakSoundness (component := c) (env := env) (by intro _; trivial) constraints channelOK).1
  have decode : c.rowInput env = openingInput row :=
    ProvableType.valueFromOffset_congr _ _ (fun _ _ => rfl)
  exact facts.2 (decode ▸ active) |> fun valid => decode ▸ valid

open scoped Classical in
private theorem guarded_values (memory : ByteMemory) (env : Environment SP1Field) (ch : RawChannel SP1Field) :
    let r := valueFromOffset QuietOpening.RowInput 0 env
    (QuietOpening.component memory).operations.interactionValuesWith ch env =
      ((QuietOpening.rowLedger memory r.1).filter (fun i => decide (i.channel = ch))).map
        (fun i => {i with mult := r.2 * i.mult}) := by
  intro r
  rw [Operations.interactionValuesWith,Component.interactionsWith_eq]
  change ((Guarded.main (QuietOpening.circuit memory) (QuietOpening.guardSupported memory)
    (varFromOffset QuietOpening.RowInput 0)).operations (size QuietOpening.RowInput)).interactionValuesWith ch env = _
  rw [Guarded.main_interactionValuesWith]
  change (((QuietOpening.main memory _).operations _).interactionValuesWith ch env).map _ = _
  rw [QuietOpening.row_values]
  have left (vars : Var QuietOpening.RowInput SP1Field) : eval env vars.1 = (eval env vars).1 := by simp only [circuit_norm]
  simp only [r,left,Guarded.eval_activity,eval_varFromOffset_valueFromOffset]

private theorem gap_values (memory : ByteMemory) (env : Environment SP1Field) :
    let r := valueFromOffset QuietOpening.RowInput 0 env
    (QuietOpening.component memory).operations.interactionValuesWith OrderedMemoryGap.channel.toRaw env =
      [OrderedMemoryGap.channel.pulledIfValue r.2 (r.1.1.previous,r.1.1.current)] := by
  intro r
  let gap := OrderedMemoryGap.channel (p := SP1Prime)
  have fixed : (QuietOpening.source memory).channel.toRaw ≠ gap.toRaw := ne_of_apply_ne RawChannel.arity (of_decide_eq_true rfl)
  have version : (versionChannel (p := SP1Prime)).toRaw ≠ gap.toRaw := ne_of_apply_ne RawChannel.name (by decide)
  rw [guarded_values]
  simp only [r,QuietOpening.rowLedger,List.filter_cons,Channel.pulledValue,Channel.emittedValue,fixed,version,
    show OrderedMemoryGap.channel.toRaw = gap.toRaw from rfl,decide_false,decide_true,Bool.false_eq_true,↓reduceIte,
    List.filter_nil,List.map_cons,List.map_nil,Channel.pulledIfValue,mul_one]

private theorem version_values (memory : ByteMemory) (env : Environment SP1Field) :
    let r := valueFromOffset QuietOpening.RowInput 0 env
    (QuietOpening.component memory).operations.interactionValuesWith versionChannel.toRaw env =
      [versionChannel.emittedValue (r.2 * r.1.2) r.1.1.version] := by
  intro r
  let ch := versionChannel (p := SP1Prime)
  have fixed : (QuietOpening.source memory).channel.toRaw ≠ ch.toRaw := ne_of_apply_ne RawChannel.arity (of_decide_eq_true rfl)
  have gap : (OrderedMemoryGap.channel (p := SP1Prime)).toRaw ≠ ch.toRaw := ne_of_apply_ne RawChannel.name (by decide)
  rw [guarded_values]
  simp only [QuietOpening.rowLedger,List.filter_cons,Channel.pulledValue,Channel.emittedValue,fixed,gap,
    show versionChannel.toRaw = ch.toRaw from rfl,decide_false,decide_true,Bool.false_eq_true,↓reduceIte,
    List.filter_nil,List.map_cons,List.map_nil]
  rfl

private theorem activity (memory : ByteMemory) (env : Environment SP1Field)
    (checked : (QuietOpening.component memory).operations.ConstraintsHold env) :
    IsBool (valueFromOffset QuietOpening.RowInput 0 env).2 := by
  let vars := varFromOffset QuietOpening.RowInput 0 (F := SP1Field)
  have bit := Guarded.activity_of_constraints (QuietOpening.circuit memory) (QuietOpening.guardSupported memory)
    vars (size QuietOpening.RowInput) env ((Component.constraintsHold_iff _).mp checked)
  simpa only [vars,Guarded.eval_activity,eval_varFromOffset_valueFromOffset] using bit

/-- A real physical opening issues a unit pull of exactly its two full-width ranks on
the whole 123-table gap ledger. This fact uses only the row's presence and activity. -/
theorem opening_gap_pull (w : EnsembleWitness (withCumulativeResources ctx)) (row : Array SP1Field)
    (found : row ∈ ((openingSlot ctx).table w).table) (active : (openingInput row).2 = 1) :
    let r := (openingInput row).1.1
    OrderedMemoryGap.channel.pulledValue (r.previous,r.current) ∈ w.interactionsWith OrderedMemoryGap.channel.toRaw := by
  intro r
  let t := (openingSlot ctx).table w
  apply (openingSlot ctx).table_interactions_subset w
  rw [Table.interactionsWith_at t (.empty SP1Field)]
  apply List.mem_flatMap.mpr
  refine ⟨row,found,?_⟩
  rw [(openingSlot ctx).table_component w,gap_values]
  change OrderedMemoryGap.channel.pulledValue _ ∈ [OrderedMemoryGap.channel.pulledIfValue (openingInput row).2 _]
  rw [active]
  exact List.mem_singleton_self _

private theorem gap_pull_not_push (pair : Word SP1Field × Word SP1Field) (gate : SP1Field) (boolean : IsBool gate) :
    ¬(OrderedMemoryGap.channel.pulledIfValue gate pair).Push := by
  apply Interaction.not_push_iff.mpr
  exact boolean.elim (fun zero => Or.inl zero) (fun one => Or.inr ⟨rfl,one⟩)

private theorem gap_value_not_push (memory : ByteMemory) (env : Environment SP1Field)
    (checked : (QuietOpening.component memory).operations.ConstraintsHold env)
    (i : Interaction SP1Field) (member : i ∈ (QuietOpening.component memory).operations.interactionValuesWith OrderedMemoryGap.channel.toRaw env) : ¬i.Push := by
  have gate := activity memory env checked
  rw [gap_values] at member
  exact (List.mem_singleton.mp member) ▸ gap_pull_not_push _ _ gate

/-- A checked quiet-opening row can only issue a unit gap pull or an inactive occurrence.
In particular its configurable version multiplicity cannot create a gap publisher. -/
theorem opening_no_gap_push (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (i : Interaction SP1Field) (member : i ∈ ((openingSlot ctx).table w).interactionsWith OrderedMemoryGap.channel.toRaw) : ¬i.Push := by
  obtain ⟨row,found,emitted⟩ := List.mem_flatMap.mp member
  have valid := (openingSlot ctx).table_constraints w checked row found
  rw [(openingSlot ctx).table_component w] at valid emitted
  exact gap_value_not_push ctx.source.sail.memory _ valid i emitted

private theorem live_version (r : QuietOpening.RowInput SP1Field) (i : Interaction SP1Field) (binary : IsBool r.2)
    (emitted : i = versionChannel.emittedValue (r.2 * r.1.2) r.1.1.version) (live : i.mult ≠ 0) :
    r.2 = 1 ∧ i = versionChannel.emittedValue r.1.2 r.1.1.version := by
  rcases binary with off | on
  · rw [emitted] at live
    exact (live (by change r.2 * _ = 0; rw [off,zero_mul])).elim
  · refine ⟨on,?_⟩
    rwa [on,one_mul] at emitted

private theorem live_row_version (memory : ByteMemory) (row : Array SP1Field) (data : ProverData SP1Field) (i : Interaction SP1Field)
    (checked : (QuietOpening.component memory).operations.ConstraintsHold (Environment.fromArray row data))
    (member : i ∈ (QuietOpening.component memory).operations.interactionValuesWith versionChannel.toRaw (Environment.fromArray row data))
    (live : i.mult ≠ 0) :
    (openingInput row).2 = 1 ∧ i = versionChannel.emittedValue (openingInput row).1.2 (openingInput row).1.1.version := by
  let env := Environment.fromArray row data
  let r := valueFromOffset QuietOpening.RowInput 0 env
  have source : r = openingInput row := ProvableType.valueFromOffset_congr _ _ (fun _ _ => rfl)
  have emitted : i = versionChannel.emittedValue (r.2 * r.1.2) r.1.1.version :=
    List.mem_singleton.mp ((version_values memory env) ▸ member)
  exact Eq.mp (congrArg (fun input : QuietOpening.RowInput SP1Field =>
    input.2 = 1 ∧ i = versionChannel.emittedValue input.1.2 input.1.1.version) source)
    (live_version r i (activity memory env checked) emitted live)

/-- Every live version publication on slot 118 identifies an active physical opening.
Its exact payload and count are the unscaled version and count decoded from that row. -/
theorem opening_version_origin (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (i : Interaction SP1Field) (member : i ∈ ((openingSlot ctx).table w).interactionsWith versionChannel.toRaw)
    (live : i.mult ≠ 0) :
    ∃ row ∈ ((openingSlot ctx).table w).table, (openingInput row).2 = 1 ∧
      i = versionChannel.emittedValue (openingInput row).1.2 (openingInput row).1.1.version := by
  obtain ⟨row,found,emitted⟩ := List.mem_flatMap.mp member
  have valid := (openingSlot ctx).table_constraints w checked row found
  rw [(openingSlot ctx).table_component w] at valid emitted
  exact ⟨row,found,live_row_version ctx.source.sail.memory row _ i valid emitted live⟩

/-- Every aligned word covered by any active physical opening equals the original
verifier-fixed memory word and lies strictly inside the opening's advertised rank pair. -/
theorem opening_word_read (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (balance : w.Balanced .logUp) (row : Array SP1Field)
    (found : row ∈ ((openingSlot ctx).table w).table) (active : (openingInput row).2 = 1)
    (key : ℕ) (aligned : key % 8 = 0) (before : Address.toNat (openingInput row).1.1.firstKey ≤ key)
    (after : key ≤ Address.toNat (openingInput row).1.1.lastKey) :
    let r := (openingInput row).1.1
    Word.toNat r.previous < key + 1 ∧ key + 1 < Word.toNat r.current ∧
      Word.isU64 r.source.value ∧ Word.toBitVec64 r.source.value = ctx.source.sail.memory.readWord key := by
  intro r
  obtain ⟨fixed,clipped⟩ := opening_source_spec w checked fit balance row found active
  have read := ctx.source.sail.memory.wordTable_read (2^45) "sp1.native.write_source_words" (by decide)
    r.source fixed key aligned ⟨clipped.sourceLower.trans before,after.trans_lt clipped.sourceUpper⟩
  exact ⟨Nat.lt_succ_of_le (clipped.gapLower.trans before),(Nat.succ_le_succ after).trans_lt clipped.gapUpper,read.2⟩

end SP1Clean.Export.NativeShard.SpatialReads
