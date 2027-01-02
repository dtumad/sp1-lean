module

public import SP1Clean.Export.BootProviders
import SP1Clean.Export.BootSnapshotLedger
public import ToClean.Air.PortBalance

/-! # Arithmetic balance of the outgoing register provider and its native reader

The boot register checker pulls the physical register index and four limbs at its row's
activity. The provider pushes the same tagged message with its original count. These
projections depend only on physical cells, even when the native channel is instantiated
at a private target snapshot.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.BootRegisterBalance
open Circuit Air.Flat Semantics Soundness
attribute [local irreducible] NativeShard.SpatialReads.Payload.assembly
/-- Complete message carried by the target register membership channel. -/
abbrev Message := StaticTable.Entry RegisterSnapshotRow

private def requested {R : Type} [One R] (r : FinalRegisterCheck.RowInput R) : Message R :=
  ⟨⟨r.1.record.addr0,r.1.record.value⟩,1⟩

private theorem registerPull (t : MemorySnapshot) (x : Var Channels.MemoryMsg SP1Field) (n : Nat) (env : Environment SP1Field) :
    ((FinalRegisterValue.main t x).operations n).interactionValuesWith (FinalRegisterValue.membership t).channel.toRaw env =
      [(FinalRegisterValue.membership t).channel.pulledValue (⟨⟨(eval env x).addr0,(eval env x).value⟩,1⟩ : Message SP1Field)] := by
  let ch := (FinalRegisterValue.membership (p := SP1Prime) t).channel
  let msg : Var Message SP1Field := ⟨⟨x.addr0,x.value⟩,1⟩
  have raw : ((FinalRegisterValue.main t x).operations n).interactionsWith ch.toRaw = [(ch.pulled msg).toRaw] := by
    simp [FinalRegisterValue.main,circuit_norm,ch,msg,FinalRegisterValue.membership,StaticTable.channel,FinalMemoryValue.channel]
  rw [Operations.interactionValuesWith,raw]
  simp only [List.map_cons,List.map_nil,Channel.eval_pulled]
  congr 2
  cases x
  simp only [msg,circuit_norm]

private theorem rowPull (t : MemorySnapshot) (x : Var FinalRegisterCheck.RowInput SP1Field) (n : Nat) (env : Environment SP1Field) :
    (((FinalRegisterCheck.circuit t).main x).operations n).interactionValuesWith (FinalRegisterValue.membership t).channel.toRaw env =
      [(FinalRegisterValue.membership t).channel.pulledIfValue (env x.2) (requested (eval env x))] := by
  let ch := (FinalRegisterValue.membership (p := SP1Prime) t).channel
  change ((Guarded.main (FinalRegisterCheck.activeCircuit t) (FinalRegisterCheck.guardSupported t) x).operations n).interactionValuesWith ch.toRaw env = _
  rw [Guarded.main_interactionValuesWith]
  change (((FinalRegisterCheck.main t x.1).operations n).interactionValuesWith ch.toRaw env).map _ = _
  rw [FinalRegisterCheck.values,registerPull]
  have off := InteractionRecovery.interactionsWith_main_eq_nil (FinalMemoryChange.circuit (p := SP1Prime) false).base ch.toRaw x.1
    (n + (FinalRegisterValue.circuit t).localLength x.1.record) (by
      simp [ch,FinalMemoryChange.circuit,circuit_norm,FinalRegisterValue.membership,StaticTable.channel,FinalMemoryChange.channel])
  simp only [FinalMemoryChange.circuit] at off
  simp only [Operations.interactionValuesWith,off,List.map_nil,List.append_nil,List.map_cons,
    Channel.pulledValue,Channel.pulledIfValue,mul_one]
  cases x with
  | mk vs enabled =>
    cases vs
    simp only [requested,circuit_norm]

/-- Recover the actual request and its weight at the physical row's offset. -/
def reader (cells : Array SP1Field) : ProvablePair Message field SP1Field :=
  let x := valueFromOffset FinalRegisterCheck.RowInput 0 (Environment.fromArray cells (.empty SP1Field))
  (requested x,x.2)

/-- The outgoing register checker's complete signed ledger comes from its committed row cells. -/
theorem reader_ledger (t : MemorySnapshot) (physical : Table SP1Field)
    (installed : physical.component = TraceGen.MixedTargetMemory.checkComponent t false) :
    physical.interactionsWith (FinalRegisterValue.membership t).channel.toRaw =
      physical.table.map (fun cells => (FinalRegisterValue.membership t).channel.pulledIfValue (reader cells).2 (reader cells).1) := by
  rw [physical.interactionsWith_at (.empty SP1Field),installed,List.map_eq_flatMap]
  apply List.flatMap_congr
  intro cells _
  let env := Environment.fromArray cells (.empty SP1Field)
  simp only [Operations.interactionValuesWith,Component.interactionsWith_eq,Component.rowOperations]
  change (((FinalRegisterCheck.circuit t).main (varFromOffset FinalRegisterCheck.RowInput 0)).operations _).interactionValuesWith _ env = _
  rw [rowPull]
  simp only [reader,← eval_varFromOffset_valueFromOffset,circuit_norm,env]

/-- Actual register words/counts paired with the public number of reader slots. -/
abbrev Input (m : Nat) := ProvablePair PrivateRegisterProvider.Rows (ProvableVector FinalRegisterCheck.RowInput m)

private def publications {R : Type} [One R] (index : Nat → R) (rs : PrivateRegisterProvider.Rows R) : PortBalance.Ports Message 32 R :=
  Vector.ofFn fun i => (⟨⟨index i.val,rs[i.val].1⟩,1⟩,rs[i.val].2)

private def ports {R : Type} [One R] {m : Nat} (index : Nat → R) (x : Input m R) : PortBalance.Input Message 32 m R :=
  (publications index x.1,x.2.map fun r => (requested r,r.2))

private theorem eval_ports {m : Nat} (env : Environment SP1Field) (x : Var (Input m) SP1Field) :
    eval env (ports (fun i => .const (i : SP1Field)) x) = ports (fun i => (i : SP1Field)) (eval env x) := by
  apply Prod.ext
  · apply Vector.ext
    intro i hi
    simp only [ports,circuit_norm]
    rw [← getElem_eval_vector (α := ProvablePair Message field)]
    simp only [publications,Vector.getElem_ofFn]
    rw [← getElem_eval_vector (α := ProvablePair Word field)]
    simp only [circuit_norm]
  · apply Vector.ext
    intro i hi
    simp only [ports,circuit_norm]
    trans (requested (eval env x.2[i]),(eval env x.2[i]).2)
    · generalize x.2[i] = row
      obtain ⟨⟨record,sel⟩,on⟩ := row
      cases record
      simp only [requested,circuit_norm]
    · exact congrArg (fun r : FinalRegisterCheck.RowInput SP1Field => (requested r,r.2))
        (getElem_eval_vector (α := FinalRegisterCheck.RowInput) env x.2 i hi)

/-- Check the signed provider and physical register pulls on one public arithmetic layout. -/
def circuit (m : Nat) : FormalAssertion SP1Field (Input m) :=
  (PortBalance.circuit Message 32 m).contramap (ports (fun i => .const (i : SP1Field))) (ports (fun i => (i : SP1Field))) eval_ports

/-- Register balance has no preconditions on the submitted ports. -/
theorem assumptions (m : Nat) (x : Input m SP1Field) : (circuit m).Assumptions x := trivial

@[no_expose] instance (m : Nat) (x : Input m SP1Field) : Decidable ((circuit m).Spec x) :=
  inferInstanceAs (Decidable (LogUpCircuit.Balanced (PortBalance.encode Message (ports (fun i => (i : SP1Field)) x))))

private theorem provider_ledger (t : MemorySnapshot) (physical : Table SP1Field) (rs : PrivateRegisterProvider.Rows SP1Field)
    (installed : physical.component = (FinalRegisterValue.membership t).component (FinalRegisterValue.membership_height_lt_uint64 t))
    (cells : physical.table = PrivateRegisterProvider.cells rs) :
    physical.interactionsWith (FinalRegisterValue.membership t).channel.toRaw =
      (publications (fun i => (i : SP1Field)) rs).toList.map fun e => (FinalRegisterValue.membership t).channel.pushedIfValue e.2 e.1 := by
  rw [StaticTable.membershipPorts_ledger _ _ _ installed]
  apply congrArg (List.map _)
  have same := StaticTable.membershipPorts_cells _ _ _ installed
  rw [cells] at same
  apply (List.map_injective_iff (f := fun e : ProvablePair Message field SP1Field => (toElements e).toArray)).mpr (fun _ _ h =>
    ProvableType.toElements_inj_iff.mp (Vector.toArray_inj.mp h))
  exact same.trans (by simp [PrivateRegisterProvider.cells,publications,Vector.toList_ofFn])

/-- Decode the checker input at its fixed native offset. -/
@[expose] def rowInput (cells : Array SP1Field) : FinalRegisterCheck.RowInput SP1Field :=
  valueFromOffset FinalRegisterCheck.RowInput 0 (Environment.fromArray cells (.empty SP1Field))

/-- The canonical vacant register read in the bounded channel layout. -/
@[expose] def inactive : FinalRegisterCheck.RowInput SP1Field := (fromElements (Vector.replicate _ 0),0)

/-- Pad the actual physical rows with disabled slots. Oversize inputs fail at the public bound. -/
@[expose] def pack? (m : Nat) (cells : List (Array SP1Field)) : Option (ProvableVector FinalRegisterCheck.RowInput m SP1Field) :=
  if fits : cells.length ≤ m then
    some ⟨((cells.map rowInput ++ List.replicate (m-cells.length) inactive).toArray),by
      simp only [List.size_toArray,List.length_append,List.length_map,List.length_replicate]
      omega⟩
  else none

theorem pack?_isSome (m : Nat) (cells : List (Array SP1Field)) : (pack? m cells).isSome = true ↔ cells.length ≤ m := by
  by_cases fits : cells.length ≤ m <;> simp [pack?,fits]

/-- The encoded reader slots retain every physical row in order, followed by inactive padding. -/
theorem pack?_rows {m : Nat} {cells : List (Array SP1Field)} {rows} (built : pack? m cells = some rows) :
    rows.toList = cells.map rowInput ++ List.replicate (m-cells.length) inactive := by
  unfold pack? at built
  split at built
  · cases Option.some.inj built
    simp
  · contradiction

private theorem ignorePadding (ch : Channel SP1Field Message) (es : List (Interaction SP1Field)) (n : Nat) :
    LogUpBalanced (es ++ List.replicate n (ch.pulledIfValue 0 (requested inactive))) ↔ LogUpBalanced es := by
  unfold LogUpBalanced
  apply forall_congr'
  intro key
  have zero : balanceOf (List.replicate n (ch.pulledIfValue 0 (requested inactive))) key = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,balanceOf_cons,ih]
      split <;> simp [Channel.pulledIfValue,Interaction.signedMult]
  rw [balanceOf_append,zero,add_zero]

/-- With the submitted native register arrays on both sides, the arithmetic verdict
is exactly conservation of those tables' membership messages, at all signed weights. -/
theorem circuit_iff (t : MemorySnapshot) {m : Nat} (x : Input m SP1Field) (bank client : Table SP1Field)
    (provider : bank.component = (FinalRegisterValue.membership t).component (FinalRegisterValue.membership_height_lt_uint64 t))
    (published : bank.table = PrivateRegisterProvider.cells x.1)
    (installed : client.component = TraceGen.MixedTargetMemory.checkComponent t false)
    (reads : pack? m client.table = some x.2) :
    (circuit m).Spec x ↔ LogUpBalanced (bank.interactionsWith (FinalRegisterValue.membership t).channel.toRaw ++
      client.interactionsWith (FinalRegisterValue.membership t).channel.toRaw) := by
  rw [provider_ledger t bank x.1 provider published,reader_ledger t client installed]
  have eq := PortBalance.circuit_iff Message (FinalRegisterValue.membership t).channel (ports (fun i => (i : SP1Field)) x)
  change (PortBalance.circuit Message 32 m).Spec (ports (fun i => (i : SP1Field)) x) ↔ _
  apply Iff.trans _ (ignorePadding (FinalRegisterValue.membership t).channel _ (m-client.length))
  simpa only [ports,Vector.toList_map,pack?_rows reads,List.map_append,List.map_map,List.map_replicate,
    Function.comp_def,reader,rowInput,List.append_assoc,show inactive.2 = 0 from rfl,Table.length] using eq

/-- The physical publisher cells and packed reader cells determine the complete outgoing
register ledger on any boot witness, including a witness assembled from an untrusted opening. -/
theorem rows_iff {ctx : InstalledAssembly.Context} (w : EnsembleWitness (NativeShard.SpatialReads.Payload.assembly ctx))
    {m : Nat} (x : Input m SP1Field)
    (published : ((BootExecution.targetMemorySlot ctx false).table w).table = PrivateRegisterProvider.cells x.1)
    (packed : pack? m ((BootExecution.targetCheckSlot ctx false).table w).table = some x.2) :
    (circuit m).Spec x ↔ LogUpBalanced (w.interactionsWith
      (FinalRegisterValue.membership (p := SP1Prime) ctx.target.sail.memorySnapshot).channel.toRaw) := by
  let t := ctx.target.sail.memorySnapshot
  let ch := (FinalRegisterValue.membership (p := SP1Prime) t).channel.toRaw
  let provider := BootExecution.targetMemorySlot ctx false
  let client := BootExecution.targetCheckSlot ctx false
  have ledger := BootExecution.target_ledger ctx w false
  change w.interactionsWith ch = (client.table w).interactionsWith ch ++ (provider.table w).interactionsWith ch at ledger
  rw [ledger]
  refine (circuit_iff t x _ _ (provider.table_component w) published (client.table_component w) packed).trans ?_
  unfold LogUpBalanced
  simp only [ch,balanceOf_append,add_comm]

/-- All five providers and the physical slots consumed on the target register channel. -/
abbrev Joint (c : FormalModel.BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (m : Nat) :=
  ProvablePair (BootProviders.Input c hc r) (ProvableVector FinalRegisterCheck.RowInput m)

/-- Both assertions use exactly the same provider columns. -/
@[expose] def withProviders (c : FormalModel.BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (m : Nat) : FormalAssertion SP1Field (Joint c hc r m) :=
  ((BootProviders.circuit c hc r).contramap (J := Joint c hc r m) Prod.fst Prod.fst (fun _ _ => by simp only [circuit_norm])).conjunction
    ((circuit m).contramap (fun x => (x.1.registers,x.2)) (fun x => (x.1.registers,x.2))
      (fun _ x => by obtain ⟨⟨_,_,_⟩,_⟩ := x; simp only [circuit_norm]))

/-- Construct the additional reader slots from the boot opening's original table 94. -/
@[expose] def joint? (c : FormalModel.BootClaim) (r : BootProviders.RamCapacity) (m : Nat) {n b k : Nat}
    (h : BootExecution.HintOpening n b k) (bank : BootProviders.Bank c r) :
    Option (Joint c (BootExecution.hintCapacity n b k) r m SP1Field) :=
  (pack? m h.registerReaderCells).map (fun reads => (BootProviders.input c r h bank,reads))

/-- The joint assertion checks the entire outgoing register channel of the boot witness
alongside the five provider assertions, including all padding and signed multiplicities. -/
theorem witness_iff {c : FormalModel.BootClaim} (w : BootExecution.OpenedWitness c) {n b k m : Nat}
    (r : BootProviders.RamCapacity) {bank : BootProviders.Bank c r} {x}
    (populated : BootProviders.populate? c r (w.toHintOpening n b k) = some bank)
    (built : joint? c r m (w.toHintOpening n b k) bank = some x) :
    let ch := (FinalRegisterValue.membership (p := SP1Prime) w.native.target.sail.memorySnapshot).channel.toRaw
    (withProviders c (BootExecution.hintCapacity n b k) r m).Spec x ↔
      (BootProviders.circuit c (BootExecution.hintCapacity n b k) r).Spec x.1 ∧ LogUpBalanced (w.rows.interactionsWith ch) := by
  intro ch
  let ctx := BootExecution.context c w.hints w.native.target
  let h := w.toHintOpening n b k
  have words := BootProviders.populated_registers (c := c) (r := r) (h := h) (bank := bank) populated
  rw [joint?,Option.map_eq_some_iff] at built
  obtain ⟨readers,packed,rfl⟩ := built
  change (_ ∧ (circuit m).Spec ((BootProviders.input c r h bank).registers,readers)) ↔ _ ∧ _
  apply and_congr_right
  intro _
  refine rows_iff w.rows _ ?_ ?_
  · change ((BootExecution.targetMemorySlot ctx false).table w.rows).table = PrivateRegisterProvider.cells (PrivateRegisterProvider.withCounts bank.registers h.registerCounts)
    rw [words]
    exact (w.registerRows_table n b k).symm
  · exact (congrArg (pack? m) (w.registerReaderCells n b k)).symm.trans packed

end SP1Clean.Export.BootRegisterBalance
