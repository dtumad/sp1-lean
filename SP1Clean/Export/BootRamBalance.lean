module

public import SP1Clean.Export.BootRamLedger
import SP1Clean.Export.BootSnapshotLedger
public import ToClean.Air.PortBalance
import SP1Clean.Proofs.Completeness.SnapshotReadDirections

/-! # Physical interval reads on the outgoing RAM channel

Each final RAM word authenticates eight bytes against the target snapshot. The first
lookup starts at the end of the reader input. Each subsequent byte uses the previous
lookup's 89 witness cells and four cells for the next address. The gate on the reader
row weights every pull, including repeated requests for the same interval.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.BootRamBalance
open Circuit Semantics Air.Flat NativeShard.SpatialReads
private abbrev bank (memory : ByteMemory) (closing : Bool) :=
  InitialMemoryLookup.membership (p := SP1Prime) memory (2^48) (SnapshotReadDirections.name closing)
private abbrev channel (m : ByteMemory) (closing : Bool) := (bank m closing).channel

private def interval (offset : Nat) : Var (StaticTable.Entry MemoryIntervalRow) SP1Field :=
  ⟨varFromOffset MemoryIntervalRow offset,1⟩

private theorem lookup_raw (m : ByteMemory) (closing : Bool) (x : Var Word SP1Field) (n : Nat) :
    ((InitialMemoryLookup.main m (2^48) x (SnapshotReadDirections.name closing)).operations n).interactionsWith (channel m closing).toRaw =
      [((channel m closing).pulled (interval n)).toRaw] := by
  let ch := (channel m closing).toRaw
  have range (i : Var Word SP1Field) (k : Nat) := InteractionRecovery.interactionsWith_main_eq_nil
    WordRangeCheck.circuit.base ch i k (by
      intro used
      have names := List.mem_map_of_mem (f := RawChannel.name) used
      change SnapshotReadDirections.name closing ∈ (WordRangeCheck.circuit (p := SP1Prime)).base.channels.map RawChannel.name at names
      cases closing <;> revert names <;> decide)
  have cmp (i : Var LtOperationUnsigned.Inputs SP1Field) (k : Nat) := InteractionRecovery.interactionsWith_main_eq_nil
    LtOperationUnsigned.circuit.base ch i k (by
      intro used
      have names := List.mem_map_of_mem (f := RawChannel.name) used
      change SnapshotReadDirections.name closing ∈ (LtOperationUnsigned.circuit (p := SP1Prime)).base.channels.map RawChannel.name at names
      cases closing <;> revert names <;> decide)
  change Operations.interactionsWith ch _ = _
  simp only [Operations.interactionsWith] at range cmp ⊢
  simp only [InitialMemoryLookup.main,LtOperationUnsigned.compareCircuit,LtOperationUnsigned.compareMain,
    FormalCircuit.toSubcircuit_interactions,FormalAssertion.toSubcircuit_interactions,circuit_norm,List.filter_append,
    List.filter_cons,range,cmp,List.append_nil,List.nil_append]
  simp only [ch,channel,bank,interval,circuit_norm,decide_true,↓reduceIte]

private theorem word_raw (m : ByteMemory) (closing : Bool) (x : Var Word SP1Field) (n : Nat) :
    let ch := channel m closing
    ((InitialMemoryRead.main m x (SnapshotReadDirections.name closing)).operations n).interactionsWith ch.toRaw =
      (ch.pulled (interval n)).toRaw :: List.ofFn (fun j : Fin 7 =>
        (ch.pulled (interval (n+89+j.val*93+4))).toRaw) := by
  intro ch
  have add (i : Var AddOperation.Inputs SP1Field) (k : Nat) := InteractionRecovery.interactionsWith_main_eq_nil
    AddOperation.circuit.base ch.toRaw i k (by
      intro used
      have names := List.mem_map_of_mem (f := RawChannel.name) used
      change SnapshotReadDirections.name closing ∈ (AddOperation.circuit (p := SP1Prime)).base.channels.map RawChannel.name at names
      cases closing <;> revert names <;> decide)
  have read := lookup_raw m closing
  dsimp only [ch] at add
  simp only [Operations.interactionsWith] at read add ⊢
  simp only [InitialMemoryRead.main,circuit_norm,FormalAssertion.toSubcircuit_interactions,
    GeneralFormalCircuit.toSubcircuit_interactions,InitialMemoryLookup.circuitNamed,List.filter_append,
    List.filter_flatten,List.map_ofFn,Function.comp_def,List.append_nil,List.nil_append,ch,read,add,List.cons_append]

/-- Offset of the interval lookup for a byte lane in a native word reader. -/
@[expose] def laneOffset (start : Nat) (lane : Fin 8) := start + lane.val * 93

private def messages (n : Nat) : Vector (Var (StaticTable.Entry MemoryIntervalRow) SP1Field) 8 :=
  Vector.ofFn fun lane => interval (laneOffset n lane)

private theorem value_raw (target : MemorySnapshot) (x : Var Channels.MemoryMsg SP1Field) (n : Nat) :
    let ch := channel target.memory true
    ((FinalRamValue.main target x).operations n).interactionsWith ch.toRaw =
      (messages n).toList.map (fun v => (ch.pulled v).toRaw) := by
  intro ch
  have off : (FinalMemoryValue.channel (p := SP1Prime) true).toRaw ≠ ch.toRaw := by
    apply ne_of_apply_ne RawChannel.name
    change (FinalMemoryValue.channel (p := SP1Prime) true).name ≠ "sp1.native.target_memory"
    decide
  have equalEmpty (l r : Var Word SP1Field) (k : Nat) :=
    InteractionRecovery.filter_interactions_formalAssertion_eq_nil (Gadgets.Equality.circuit Word)
      ch.toRaw (l,r) (by simp [circuit_norm]) (by simp [circuit_norm]) (n := k)
  have keep := word_raw target.memory true (MemoryBoundary.address x) n
  change ((InitialMemoryRead.main target.memory _ "sp1.native.target_memory").operations n).interactionsWith ch.toRaw = _ at keep
  simp only [Operations.interactionsWith] at keep ⊢
  simp only [FinalRamValue.main,circuit_norm,GeneralFormalCircuit.toSubcircuit_interactions,InitialMemoryRead.circuitNamed,
    List.filter_append,equalEmpty,List.filter_cons,ChannelInteraction.toRaw_channel,off,decide_false,↓reduceIte,
    List.filter_nil,List.nil_append,List.append_nil,keep]
  rw [messages,Vector.toList_ofFn,List.map_ofFn,List.ofFn_succ]
  simp only [laneOffset,Function.comp_def,Fin.val_zero,Nat.zero_mul,Nat.add_zero,Fin.val_succ]
  congr 2

private theorem guarded_values (target : MemorySnapshot) (x : Var FinalRamCheck.RowInput SP1Field)
    (n : Nat) (env : Environment SP1Field) :
    let ch := channel target.memory true
    (((FinalRamCheck.circuit target).main x).operations n).interactionValuesWith ch.toRaw env =
      (messages n).toList.map (fun v => ch.pulledIfValue (env x.2) (eval env v)) := by
  intro ch
  change ((Guarded.main (FinalRamCheck.activeCircuit target) (FinalRamCheck.guardSupported target) x).operations n).interactionValuesWith _ env = _
  rw [Guarded.main_interactionValuesWith]
  change (((FinalRamCheck.main target x.1).operations n).interactionValuesWith _ env).map _ = _
  rw [FinalRamCheck.values]
  have off := InteractionRecovery.interactionsWith_main_eq_nil (FinalMemoryChange.circuit (p := SP1Prime) true).base ch.toRaw
    ⟨x.1.record,x.1.selected⟩ (n+(FinalRamValue.circuit target).localLength x.1.record) (by
      intro used
      have ns := List.mem_map_of_mem (f := RawChannel.name) used
      change "sp1.native.target_memory" ∈ (FinalMemoryChange.circuit (p := SP1Prime) true).base.channels.map RawChannel.name at ns
      revert ns; decide)
  simp only [FinalMemoryChange.circuit] at off
  have pulled := value_raw target x.1.record n
  change Operations.interactionsWith ch.toRaw _ = _ at pulled
  simp only [Operations.interactionValuesWith,pulled,off,List.map_nil,List.append_nil,List.map_map,
    Function.comp_def,Channel.eval_pulled,Channel.pulledValue,Channel.pulledIfValue,mul_one]
  rfl

/-- Eight interval pulls in byte order, decoded from the committed lookup cells and
weighted by the activity of the physical RAM reader. -/
@[expose] def ports (cells : Array SP1Field) : Vector BootRamLedger.Port 8 :=
  let env := Environment.fromArray cells (.empty SP1Field)
  let enabled := (valueFromOffset FinalRamCheck.RowInput 0 env).2
  Vector.ofFn fun lane =>
    (⟨valueFromOffset MemoryIntervalRow (laneOffset (size FinalRamCheck.RowInput) lane) env,1⟩,enabled)

/-- The outgoing RAM reader emits exactly these eight membership pulls per physical
row, with all original interval fields, including on disabled and repeated rows. -/
theorem reader_ledger (target : MemorySnapshot) (physical : Table SP1Field)
    (installed : physical.component = TraceGen.MixedTargetMemory.checkComponent target true) :
    let ch := (TraceGen.MixedTargetMemory.targetMembers target true).channel
    physical.interactionsWith ch.toRaw = physical.table.flatMap fun cells =>
      (ports cells).toList.map (fun e => ch.pulledIfValue e.2 e.1) := by
  intro ch
  rw [physical.interactionsWith_at (.empty SP1Field),installed]
  apply List.flatMap_congr
  intro cells _
  let env := Environment.fromArray cells (.empty SP1Field)
  simp only [Operations.interactionValuesWith,Component.interactionsWith_eq,Component.rowOperations]
  change (((FinalRamCheck.circuit target).main (varFromOffset FinalRamCheck.RowInput 0)).operations _).interactionValuesWith
    (channel target.memory true).toRaw env = _
  rw [guarded_values]
  simp only [messages,ports,interval,Vector.toList_ofFn,List.map_ofFn,Function.comp_def,env,
    ← eval_varFromOffset_valueFromOffset,circuit_norm]
  rfl

/-- Pulls in native row order and byte order within each word. -/
@[expose] def reads (cells : List (Array SP1Field)) : List BootRamLedger.Port :=
  cells.flatMap fun row => (ports row).toList

/-- Every physical RAM reader emits exactly eight occurrences, including disabled ones. -/
theorem reads_length (cells : List (Array SP1Field)) : (reads cells).length = 8 * cells.length := by
  simp [reads,List.length_flatMap,Nat.mul_comm]

/-- Public arithmetic assertion for the sparse publications and eight pulls per reader row. -/
abbrev circuit (publishers rows : Nat) :=
  PortBalance.circuit (F := SP1Field) (StaticTable.Entry MemoryIntervalRow) publishers (8*rows)

instance {publishers rows : Nat}
    (x : PortBalance.Input (StaticTable.Entry MemoryIntervalRow) publishers (8*rows) SP1Field) :
    Decidable ((circuit publishers rows).Spec x) :=
  inferInstanceAs (Decidable (LogUpCircuit.Balanced (PortBalance.encode _ x)))

/-- Pack the actual reader and publisher cells at public capacities, rejecting truncation. -/
@[expose] def pack? (publishers rows : Nat) (ps : List BootRamLedger.Port) (cells : List (Array SP1Field)) :
    Option (PortBalance.Input (StaticTable.Entry MemoryIntervalRow) publishers (8*rows) SP1Field) :=
  if ps.length ≤ publishers ∧ cells.length ≤ rows then
    some (BootRamLedger.pack publishers ps,BootRamLedger.pack (8*rows) (reads cells))
  else none

theorem pack?_isSome (publishers rows : Nat) (ps : List BootRamLedger.Port) (cells : List (Array SP1Field)) :
    (pack? publishers rows ps cells).isSome = true ↔ ps.length ≤ publishers ∧ cells.length ≤ rows := by
  by_cases fits : ps.length ≤ publishers ∧ cells.length ≤ rows <;> simp [pack?,fits]

private theorem balance_pack (send : BootRamLedger.Port → Interaction SP1Field)
    (inactive : (send (0,0)).signedMult = 0) {m : Nat} (ps : List BootRamLedger.Port)
    (fits : ps.length ≤ m) (key : Array SP1Field) :
    balanceOf ((BootRamLedger.pack m ps).toList.map send) key = balanceOf (ps.map send) key := by
  rw [BootRamLedger.pack_list ps fits,List.map_append,List.map_replicate,balanceOf_append]
  have zero (n : Nat) : balanceOf (List.replicate n (send (0,0))) key = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,balanceOf_cons,ih,inactive,ite_self,add_zero]
  rw [zero,add_zero]

/-- Any sparse bank with the original signed totals can be paired with the reader.
This covers both the native funded rows and a bank restored from a private opening. -/
theorem rows_of_publications_iff {ctx : InstalledAssembly.Context}
    (w : EnsembleWitness (NativeShard.SpatialReads.Payload.assembly ctx)) {publishers rows : Nat} {x}
    (ps : List BootRamLedger.Port)
    (funds : let ch := (TraceGen.MixedTargetMemory.targetMembers ctx.target.sail.memorySnapshot true).channel
      ∀ key, balanceOf (((BootExecution.targetMemorySlot ctx true).table w).interactionsWith ch.toRaw) key =
        balanceOf (ps.map fun e => ch.pushedIfValue e.2 e.1) key)
    (packed : pack? publishers rows ps ((BootExecution.targetCheckSlot ctx true).table w).table = some x) :
    (circuit publishers rows).Spec x ↔ LogUpBalanced (w.interactionsWith (SnapshotMembership.channel ctx true true)) := by
  let t : StaticTable SP1Field MemoryIntervalRow := TraceGen.MixedTargetMemory.targetMembers ctx.target.sail.memorySnapshot true
  let client := (BootExecution.targetCheckSlot ctx true).table w
  let bank := (BootExecution.targetMemorySlot ctx true).table w
  change ∀ key, balanceOf (bank.interactionsWith t.channel.toRaw) key =
    balanceOf (ps.map fun e => t.channel.pushedIfValue e.2 e.1) key at funds
  change pack? publishers rows ps client.table = some x at packed
  unfold pack? at packed
  split at packed
  next fits =>
    cases Option.some.inj packed
    rw [circuit,PortBalance.circuit_iff (StaticTable.Entry MemoryIntervalRow) (a := publishers) (b := 8*rows)
      t.channel,BootExecution.target_ledger]
    change LogUpBalanced (_ ++ _) ↔ LogUpBalanced (client.interactionsWith t.channel.toRaw ++ bank.interactionsWith t.channel.toRaw)
    have actual := reader_ledger _ client ((BootExecution.targetCheckSlot ctx true).table_component w)
    change client.interactionsWith t.channel.toRaw = client.table.flatMap (fun row =>
      (ports row).toList.map (fun e => t.channel.pulledIfValue e.2 e.1)) at actual
    rw [actual]
    unfold LogUpBalanced
    apply forall_congr'
    intro key
    have fitsReads : (reads client.table).length ≤ 8*rows := by rw [reads_length]; exact Nat.mul_le_mul_left _ fits.2
    dsimp only [Prod.fst,Prod.snd]
    rw [balanceOf_append,balanceOf_append,
      balance_pack (fun e => t.channel.pushedIfValue e.2 e.1) (by rfl) ps fits.1,
      balance_pack (fun e => t.channel.pulledIfValue e.2 e.1) (by simp [Channel.pulledIfValue,Interaction.signedMult]) _ fitsReads,
      funds key]
    simp only [reads,List.map_flatMap,add_comm]
  next => contradiction

/-- At any capacities that fit, the arithmetic assertion checks exactly the outgoing RAM
ledger of the complete native witness, including inactive reads and signed publications. -/
theorem rows_iff {ctx : InstalledAssembly.Context}
    (w : EnsembleWitness (NativeShard.SpatialReads.Payload.assembly ctx)) {publishers rows : Nat} {x}
    (packed : pack? publishers rows
      (StaticTable.fundedMembershipPorts MemoryIntervalRow ((BootExecution.targetMemorySlot ctx true).table w))
      ((BootExecution.targetCheckSlot ctx true).table w).table = some x) :
    (circuit publishers rows).Spec x ↔ LogUpBalanced (w.interactionsWith (SnapshotMembership.channel ctx true true)) := by
  let t := TraceGen.MixedTargetMemory.targetMembers ctx.target.sail.memorySnapshot true
  let slot := BootExecution.targetMemorySlot ctx true
  exact rows_of_publications_iff w _ (fun key =>
    (t.fundedMembershipPorts_balance _ (slot.table w) (slot.table_component w) key).symm) packed

end SP1Clean.Export.BootRamBalance
