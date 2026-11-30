import SP1Clean.Soundness.HostQueueCPUOrder
import SP1Clean.Soundness.HostCommitBank
import SP1Clean.Semantics.Host.QueueReplay
import SP1Clean.Semantics.Host.HostReceiptProfile
import SP1Clean.Proofs.Chips.HostHaltChip.Bridge
import SP1Clean.Proofs.Chips.HostNoopChip.Bridge

/-! # Queue actions in the complete installed HostCall inventory

The installed control handlers preserve the hint queue and exclude WRITE. The remaining
receivers are exactly HINT_READ and the two HINT_LEN variants. Their physical rows determine
the semantic queue actions, including the natural read length rather than its modular image.
-/

namespace SP1Clean.Soundness.HostQueueCallProjection

open Circuit Air.Flat Semantics HostHintReadLocal HostQueueOrder HostQueueCPUOrder

variable {includeVerify : Bool}
variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

/-- Use Clean's field equality when projecting the original physical balance. -/
local instance cleanBalanceDecidableEq : DecidableEq (ZMod p) := FiniteField.instDecidableEq

local instance projectionLimbBound : Fact (2 ^ 17 < p) := ⟨by have := Fact.out (p := 2 ^ 25 < p); omega⟩

def project (message : HostCallChip.Message (ZMod p)) : Option HintQueue.Event :=
  queueCallEvent? (Word.toBitVec64 message.code) (Word.toBitVec64 message.arg2)
    (Word.toBitVec64 message.result)

def safe (message : HostCallChip.Message (ZMod p)) : Prop :=
  Word.toBitVec64 message.code ≠ SyscallKind.write.code

private def ControlCode (includeVerify : Bool) (code : Word (ZMod p)) : Prop :=
  code = 0 ∨ (∃ kind, (kind = .enter ∨ includeVerify = true) ∧ code = HostNoopChip.codeWord kind) ∨
    code = HostCommitChip.codeWord false ∨ code = HostCommitChip.codeWord true

private theorem control_code (receiver : HostLocalHandoff.Receiver (p := p))
    (member : receiver ∈ (HostCallReceivers.availableFor (p := p) includeVerify).take 18)
    (env : Environment (ZMod p)) (constraints : receiver.component.operations.ConstraintsHold env)
    (bytes : receiver.component.operations.ChannelGuarantees Channels.byteChannel.toRaw env)
    (active : env receiver.activity = 1) :
    ControlCode includeVerify (receiver.message env).code := by
  change receiver ∈ ([HostCallReceivers.halt, HostCallReceivers.profileNoop includeVerify] ++
    (List.ofFn fun slot => HostCallReceivers.commit false slot) ++
    (List.ofFn fun slot => HostCallReceivers.commit true slot)) at member
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn] at member
  rcases member with ((rfl | rfl) | ⟨slot, rfl⟩) | ⟨slot, rfl⟩
  · have valid := HostHaltChip.row_spec_of_byte env
      ((Component.constraintsHold_iff env).mp constraints) ((Component.channelGuarantees_iff env _).mp bytes)
    change HostHaltChip.Spec (valueFromOffset HostHaltChip.Inputs 0 env) at valid
    rw [HostCallReceivers.halt_message]
    exact Or.inl valid.1
  · obtain ⟨kind, permitted, valid⟩ := HostCallReceivers.profileNoop_spec includeVerify env constraints active
    rw [HostCallReceivers.profileNoop_message includeVerify]
    exact Or.inr (Or.inl ⟨kind, permitted, valid.1⟩)
  · rw [HostCallReceivers.commit_activity] at active
    have valid := HostCommitBank.commit_spec_of_byte false slot env constraints bytes active
    change HostCommitChip.Spec false slot (valueFromOffset HostCommitChip.RowInput 0 env).1 at valid
    rw [HostCallReceivers.commit_message]
    exact Or.inr (Or.inr (Or.inl valid.1.1))
  · rw [HostCallReceivers.commit_activity] at active
    have valid := HostCommitBank.commit_spec_of_byte true slot env constraints bytes active
    change HostCommitChip.Spec true slot (valueFromOffset HostCommitChip.RowInput 0 env).1 at valid
    rw [HostCallReceivers.commit_message]
    exact Or.inr (Or.inr (Or.inr valid.1.1))

private theorem control_projection (message : HostCallChip.Message (ZMod p))
    (code : ControlCode includeVerify message.code) :
    safe message ∧ project message = none ∧ HostReceiptProfile.code includeVerify (Word.toBitVec64 message.code) := by
  have small (n : ℕ) (bound : n < 2 ^ 17) : ((n : ℕ) : ZMod p).val = n :=
    ZMod.val_natCast_of_lt (lt_trans bound (Fact.out (p := 2 ^ 17 < p)))
  have three : (3 : ZMod p).val = 3 := small 3 (by decide)
  have sixteen : (16 : ZMod p).val = 16 := small 16 (by decide)
  have twentySix : (26 : ZMod p).val = 26 := small 26 (by decide)
  rcases code with code | ⟨kind, permitted, code⟩ | code | code
  case inr.inl =>
    cases kind with
    | enter =>
      refine ⟨?_, ?_, HostReceiptProfile.of_six includeVerify ?_⟩ <;>
        simp [safe, project, code, HostNoopChip.codeWord, Word.toBitVec64, Word.toNat, three,
          queueCallEvent?, HostReceiptProfile.code, HostReceiptProfile.kinds, HostReceiptProfile.commonKinds, or_and_right, exists_or,
          SyscallKind.decode?_eq_some_iff, SyscallKind.code]
    | verify =>
      have enabled : includeVerify = true := permitted.resolve_left (by decide)
      have value : (27 : ZMod p).val = 27 := small 27 (by decide)
      simp [safe, project, code, HostNoopChip.codeWord, Word.toBitVec64, Word.toNat, value,
        queueCallEvent?, enabled, HostReceiptProfile.code, HostReceiptProfile.kinds, HostReceiptProfile.commonKinds,
        or_and_right, exists_or, SyscallKind.decode?_eq_some_iff, SyscallKind.code]
  all_goals
    refine ⟨?_, ?_, HostReceiptProfile.of_six includeVerify ?_⟩ <;>
      simp [safe, project, code, HostCommitChip.codeWord,
        Word.toBitVec64, Word.toNat, sixteen, twentySix, queueCallEvent?, HostReceiptProfile.code,
        HostReceiptProfile.kinds, HostReceiptProfile.commonKinds, or_and_right, exists_or, SyscallKind.decode?_eq_some_iff, SyscallKind.code]

/-- Both queue operations have the exact action decoded from their complete call. -/
theorem queue_projection (row : Row (p := p)) (valid : (view row.1).component.Spec row.2)
    (active : row.2 (view row.1).activity = 1) :
    safe (call row) ∧ project (call row) = some (HostQueueHistory.event row) := by
  rcases row with ⟨index, env⟩
  cases index with
  | none =>
    have valid := read_active_spec env valid active
    have length : Word.isU64 (HostHintReadCoverage.input env).call.arg2 := by
      rw [valid.2.2.2.1]
      exact valid.2.2.2.2.2.2.2.1.2.1
    simp only [safe, project, call, valid.1, HostHintReadChip.codeWord,
      Target.toBitVec64_bitVecToWord, queueCallEvent?, SyscallKind.code,
      BitVec.reduceEq, ↓reduceIte, Word.toBitVec64_toNat length, HostQueueHistory.event]
    decide
  | some empty =>
    have valid := length_active_spec empty env valid active
    simp only [safe, project, call, valid.1, HostHintLengthChip.codeWord,
      Target.toBitVec64_bitVecToWord, queueCallEvent?, SyscallKind.code,
      ↓reduceIte, HostQueueHistory.event]
    decide

private theorem control_run (receiver : HostLocalHandoff.Receiver (p := p))
    (member : receiver ∈ (HostCallReceivers.availableFor (p := p) includeVerify).take 18)
    (env : Environment (ZMod p)) (constraints : receiver.component.operations.ConstraintsHold env)
    (bytes : receiver.component.operations.ChannelGuarantees Channels.byteChannel.toRaw env)
    (active : env receiver.activity = 1)
    (host : HostState) (running : host.exitCode = none) (policy : HostPolicy)
    (characteristic : policy.characteristic = p) (context : HostReadContext)
    (observed : context.register 5 = some (Word.toBitVec64 (receiver.message env).code) ∧
      context.register 10 = some (Word.toBitVec64 (receiver.message env).arg1) ∧
      context.register 11 = some (Word.toBitVec64 (receiver.message env).arg2)) :
    ∃ execution, host.run policy context = some execution ∧
      execution.result = Word.toBitVec64 (receiver.message env).result ∧ execution.effect.write = none := by
  change receiver ∈ ([HostCallReceivers.halt, HostCallReceivers.profileNoop includeVerify] ++
    (List.ofFn fun slot => HostCallReceivers.commit false slot) ++
    (List.ofFn fun slot => HostCallReceivers.commit true slot)) at member
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn] at member
  rcases member with ((rfl | rfl) | ⟨slot, rfl⟩) | ⟨slot, rfl⟩
  · have valid := HostHaltChip.row_spec_of_byte env
      ((Component.constraintsHold_iff env).mp constraints) ((Component.channelGuarantees_iff env _).mp bytes)
    change HostHaltChip.Spec (valueFromOffset HostHaltChip.Inputs 0 env) at valid
    rw [HostCallReceivers.halt_message] at observed ⊢
    exact ⟨_, HostHaltChip.run_of_spec _ valid host running policy characteristic context
      observed.1 observed.2.1 observed.2.2, rfl, rfl⟩
  · obtain ⟨kind, permitted, valid⟩ := HostCallReceivers.profileNoop_spec includeVerify env constraints active
    rw [HostCallReceivers.profileNoop_message includeVerify] at observed ⊢
    exact ⟨_, HostNoopChip.run_of_spec kind _ valid host running policy context
      observed.1 observed.2.1 observed.2.2, rfl, rfl⟩
  · rw [HostCallReceivers.commit_activity] at active
    have valid := HostCommitBank.commit_spec_of_byte false slot env constraints bytes active
    change HostCommitChip.Spec false slot (valueFromOffset HostCommitChip.RowInput 0 env).1 at valid
    rw [HostCallReceivers.commit_message] at observed ⊢
    exact ⟨_, HostCommitChip.run_of_callSpec false slot _ valid.1 host running policy characteristic context
      observed.1 observed.2.1 observed.2.2, rfl, rfl⟩
  · rw [HostCallReceivers.commit_activity] at active
    have valid := HostCommitBank.commit_spec_of_byte true slot env constraints bytes active
    change HostCommitChip.Spec true slot (valueFromOffset HostCommitChip.RowInput 0 env).1 at valid
    rw [HostCallReceivers.commit_message] at observed ⊢
    exact ⟨_, HostCommitChip.run_of_callSpec true slot _ valid.1 host running policy characteristic context
      observed.1 observed.2.1 observed.2.2, rfl, rfl⟩

private theorem controls_run (receivers : List (HostLocalHandoff.Receiver (p := p)))
    (tables : List (Table (ZMod p)))
    (aligned : List.Forall₂ (fun receiver table => receiver.component = table.component) receivers tables)
    (registered : ∀ receiver ∈ receivers, receiver ∈ (HostCallReceivers.availableFor (p := p) includeVerify).take 18)
    (constraints : ∀ table ∈ tables, table.Constraints)
    (bytes : ∀ table ∈ tables, table.ChannelGuarantees Channels.byteChannel.toRaw)
    (message : HostCallChip.Message (ZMod p)) (member : message ∈ ReceiverView.messages receivers tables)
    (host : HostState) (running : host.exitCode = none) (policy : HostPolicy)
    (characteristic : policy.characteristic = p) (context : HostReadContext)
    (observed : context.register 5 = some (Word.toBitVec64 message.code) ∧
      context.register 10 = some (Word.toBitVec64 message.arg1) ∧
      context.register 11 = some (Word.toBitVec64 message.arg2)) :
    ∃ execution, host.run policy context = some execution ∧
      execution.result = Word.toBitVec64 message.result ∧ execution.effect.write = none := by
  induction aligned with
  | nil => simp [ReceiverView.messages, TransitionView.readIndexedRows] at member
  | @cons receiver table receivers tables same aligned ih =>
    rw [ReceiverView.messages_cons] at member
    rcases List.mem_append.mp member with first | rest
    · obtain ⟨physical, physicalMem, rfl⟩ := List.mem_map.mp first
      obtain ⟨physicalMem, active⟩ := List.mem_filter.mp physicalMem
      have active := of_decide_eq_true active
      apply control_run receiver (registered receiver (List.mem_cons_self ..))
        (table.environment physical) ?_ ?_ active host running policy characteristic context observed
      · rw [same]
        exact constraints table (List.mem_cons_self ..) physical physicalMem
      · rw [same]
        exact bytes table (List.mem_cons_self ..) physical physicalMem
    · exact ih (fun receiver member => registered receiver (List.mem_cons_of_mem _ member))
        (fun table member => constraints table (List.mem_cons_of_mem _ member))
        (fun table member => bytes table (List.mem_cons_of_mem _ member)) rest

private theorem controls_projection (receivers : List (HostLocalHandoff.Receiver (p := p)))
    (tables : List (Table (ZMod p)))
    (aligned : List.Forall₂ (fun receiver table => receiver.component = table.component) receivers tables)
    (registered : ∀ receiver ∈ receivers, receiver ∈ (HostCallReceivers.availableFor (p := p) includeVerify).take 18)
    (constraints : ∀ table ∈ tables, table.Constraints)
    (bytes : ∀ table ∈ tables, table.ChannelGuarantees Channels.byteChannel.toRaw) :
    ∀ message ∈ ReceiverView.messages receivers tables,
      safe message ∧ project message = none ∧ HostReceiptProfile.code includeVerify (Word.toBitVec64 message.code) := by
  induction aligned with
  | nil => simp [ReceiverView.messages, TransitionView.readIndexedRows]
  | @cons receiver table receivers tables same aligned ih =>
    intro message member
    rw [ReceiverView.messages_cons] at member
    rcases List.mem_append.mp member with first | rest
    · obtain ⟨physical, physicalMem, rfl⟩ := List.mem_map.mp first
      obtain ⟨physicalMem, active⟩ := List.mem_filter.mp physicalMem
      have active := of_decide_eq_true active
      apply control_projection
      apply control_code receiver (registered receiver (List.mem_cons_self ..)) _ ?_ ?_ active
      · rw [same]
        exact constraints table (List.mem_cons_self ..) physical physicalMem
      · rw [same]
        exact bytes table (List.mem_cons_self ..) physical physicalMem
    · exact ih (fun receiver member => registered receiver (List.mem_cons_of_mem _ member))
        (fun table member => constraints table (List.mem_cons_of_mem _ member))
        (fun table member => bytes table (List.mem_cons_of_mem _ member)) message rest

private def queueReceiver : Index → HostLocalHandoff.Receiver (p := p)
  | none => HostHintReadHandoff.receiver
  | some empty => HostCallReceivers.hintLength empty

private theorem queue_message (index : Index) (env : Environment (ZMod p)) :
    (queueReceiver index).message env = call (index, env) := by
  cases index with
  | none => simp only [queueReceiver, HostHintReadHandoff.receiver, call]
  | some empty =>
    have evaluated (input : Var HostHintLengthChip.Inputs (ZMod p)) : eval env input.call = (eval env input).call := by
      cases input
      simp only [circuit_norm]
    simp only [queueReceiver, HostCallReceivers.hintLength, evaluated, HostHintLengthChip.RowInput, varFromOffset_pair, eval_varFromOffset_valueFromOffset]
    rfl

private theorem queue_messages (tables : List (Table (ZMod p))) :
    ReceiverView.messages (indices.map queueReceiver) tables =
      (activeRows tables).map call := by
  simp only [ReceiverView.messages, activeRows, TransitionView.readIndexedActiveRows, TransitionView.readIndexedRows, List.zip_map_left,
    List.flatMap_map, List.filter_flatMap, List.filter_map, List.map_flatMap, List.map_map, Function.comp_def]
  apply List.flatMap_congr
  intro pair _
  have enabled (i : Index) : (queueReceiver (p := p) i).activity = (view i).activity := by
    cases i <;> rfl
  simp only [Prod.map, id_eq, enabled]
  apply List.map_congr_left
  intro physical _
  exact queue_message pair.1 (pair.2.environment physical)

variable {image : ProgramImage} {source : ExecutionSnapshot}
  {resources : List (Component (ZMod p))} {channels : List (RawChannel (ZMod p))}
  {names : ((HostLocalCore.tables image source
    ((HostHintReadHandoff.receiver :: HostCallReceivers.availableFor includeVerify).map (·.component) ++
      (HostHintReadHandoff.wordResources ++ resources))).map (·.circuit.name)).Nodup}
  {channelNames : ((HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)).map (·.name)).Nodup}
  {tableChannels : ∀ component ∈ ((HostHintReadHandoff.receiver :: HostCallReceivers.availableFor includeVerify).map (·.component) ++
      (HostHintReadHandoff.wordResources ++ resources)),
    component.circuit.channels ⊆ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)}

/-- Physical control and commitment handlers in the installed receiver prefix. -/
def controlTables
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels)) :=
  ((HostLocalHandoff.receiverTables witness).drop 1).take 18

/-- Every selected control table is an original physical table of the witness. -/
theorem controlTables_mem
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels))
    (table : Table (ZMod p)) (member : table ∈ controlTables witness) : table ∈ witness.tables :=
  List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take member)))

/-- Complete calls split into queue handlers and the retained control/commitment inventory. -/
theorem calls_split
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels)) :
    (HostLocalHandoff.calls witness).Perm
      ((HostQueueOrder.activeRows (queueTables witness)).map call ++
        ReceiverView.messages ((HostCallReceivers.availableFor (p := p) includeVerify).take 18) (controlTables witness)) := by
  have head : HostLocalHandoff.receiverTables witness =
      handlerTable witness :: (HostLocalHandoff.receiverTables witness).drop 1 := by
    have bound := (HostLocalHandoff.receiverTables_aligned witness).length_eq
    change (HostHintReadHandoff.receiver :: HostCallReceivers.availableFor includeVerify).length =
      (HostLocalHandoff.receiverTables witness).length at bound
    exact (List.cons_getElem_drop_succ (l := HostLocalHandoff.receiverTables witness) (n := 0)
      (h := by simp only [List.length_cons] at bound; omega)).symm
  rw [← queue_messages, queueTables]
  change (ReceiverView.messages (HostHintReadHandoff.receiver :: HostCallReceivers.availableFor includeVerify)
    (HostLocalHandoff.receiverTables witness)).Perm _
  conv_lhs => rw [head, ReceiverView.messages_cons,
    ReceiverView.messages_take_drop (HostCallReceivers.availableFor includeVerify) _ 18]
  change List.Perm (α := HostCallChip.Message (ZMod p)) (_ ++ (_ ++ _))
    ((ReceiverView.messages (HostHintReadHandoff.receiver :: [HostCallReceivers.hintLength false,
      HostCallReceivers.hintLength true]) (handlerTable witness ::
        (HostLocalHandoff.receiverTables witness).drop 19)) ++ _)
  rw [ReceiverView.messages_cons]
  simp only [List.drop_drop]
  exact (List.Perm.refl _).append List.perm_append_comm |>.trans
    (List.Perm.of_eq (List.append_assoc _ _ _).symm)

private theorem control_calls_of_guarantees
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels))
    (constraints : witness.Constraints)
    (bytes : ∀ table ∈ witness.tables, table.ChannelGuarantees Channels.byteChannel.toRaw) :
    ∀ message ∈ ReceiverView.messages ((HostCallReceivers.availableFor (p := p) includeVerify).take 18) (controlTables witness),
      safe message ∧ project message = none ∧ HostReceiptProfile.code includeVerify (Word.toBitVec64 message.code) := by
  have aligned := ReceiverView.aligned_of_map_eq ((HostCallReceivers.availableFor (p := p) includeVerify).take 18)
    (controlTables witness) (by
      simp only [controlTables, List.map_take, List.map_drop, HostLocalHandoff.receiverTables_components,
        List.map_cons, List.drop_succ_cons, List.drop_zero])
  exact controls_projection _ _ aligned (fun _ present => present)
    (fun table present => constraints table (controlTables_mem witness table present))
    (fun table present => bytes table
      (controlTables_mem witness table present))

/-- The registered host codes follow from the control Byte guarantees and actual guarded queue specifications. -/
theorem calls_code_of_guarantees
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels))
    (constraints : witness.Constraints)
    (bytes : ∀ table ∈ witness.tables, table.ChannelGuarantees Channels.byteChannel.toRaw)
    (specs : ∀ table ∈ queueTables witness, table.Spec)
    (message : HostCallChip.Message (ZMod p)) (member : message ∈ HostLocalHandoff.calls witness) :
    HostReceiptProfile.code includeVerify (Word.toBitVec64 message.code) := by
  rcases List.mem_append.mp ((calls_split witness).mem_iff.mp member) with queue | control
  · obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp queue
    have valid := rows_spec _ (queueTables_aligned witness) specs row rowMem
    have active := (TransitionView.mem_readIndexedActiveRows.mp rowMem).2
    apply HostReceiptProfile.of_six includeVerify
    rcases row with ⟨index, env⟩
    cases index with
    | none =>
      have valid := read_active_spec env valid active
      refine ⟨.hintRead, by decide, (SyscallKind.decode?_eq_some_iff _ _).mpr ?_⟩
      simp only [call, valid.1, HostHintReadChip.codeWord, Target.toBitVec64_bitVecToWord]
    | some empty =>
      have valid := length_active_spec empty env valid active
      refine ⟨.hintLength, by decide, (SyscallKind.decode?_eq_some_iff _ _).mpr ?_⟩
      simp only [call, valid.1, HostHintLengthChip.codeWord, Target.toBitVec64_bitVecToWord]
  · exact (control_calls_of_guarantees witness constraints bytes message control).2.2

/-- Every message received by the selected handler inventory has a unique registered full code. -/
theorem calls_code
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels))
    (interface : ExtensionInterface (HostCallReceivers.availableFor includeVerify) resources)
    (constraints : witness.Constraints) (balanced : witness.BalancedChannel Channels.byteChannel.toRaw)
    (specs : ∀ table ∈ queueTables witness, table.Spec)
    (message : HostCallChip.Message (ZMod p)) (member : message ∈ HostLocalHandoff.calls witness) :
    HostReceiptProfile.code includeVerify (Word.toBitVec64 message.code) := by
  exact calls_code_of_guarantees witness constraints (byte_guarantees witness interface constraints balanced) specs message member

/-- Every nonqueue control receiver operates on the concrete running host from its own Byte guarantees. -/
theorem calls_run_or_queue_of_guarantees
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels))
    (constraints : witness.Constraints)
    (bytes : ∀ table ∈ witness.tables, table.ChannelGuarantees Channels.byteChannel.toRaw)
    (message : HostCallChip.Message (ZMod p)) (member : message ∈ HostLocalHandoff.calls witness) :
    (∃ row ∈ HostQueueOrder.activeRows (queueTables witness), message = call row) ∨
    (Word.toBitVec64 message.code ≠ SyscallKind.hintRead.code ∧
      ∀ (host : HostState), host.exitCode = none → ∀ (policy : HostPolicy), policy.characteristic = p →
      ∀ (context : HostReadContext),
        (context.register 5 = some (Word.toBitVec64 message.code) ∧
          context.register 10 = some (Word.toBitVec64 message.arg1) ∧
          context.register 11 = some (Word.toBitVec64 message.arg2)) →
        ∃ execution, host.run policy context = some execution ∧
          execution.result = Word.toBitVec64 message.result ∧ execution.effect.write = none) := by
  rcases List.mem_append.mp ((calls_split witness).mem_iff.mp member) with queue | control
  · obtain ⟨row, rowMem, same⟩ := List.mem_map.mp queue
    exact Or.inl ⟨row, rowMem, same.symm⟩
  · right
    constructor
    · have projected := (control_calls_of_guarantees witness constraints bytes message control).2.1
      intro read
      simp only [project, read, queueCallEvent?, SyscallKind.code, BitVec.reduceEq, ↓reduceIte] at projected
      cases projected
    · have aligned := ReceiverView.aligned_of_map_eq ((HostCallReceivers.availableFor (p := p) includeVerify).take 18)
        (controlTables witness) (by
          simp only [controlTables, List.map_take, List.map_drop, HostLocalHandoff.receiverTables_components,
            List.map_cons, List.drop_succ_cons, List.drop_zero])
      exact controls_run _ _ aligned (fun _ present => present)
        (fun table present => constraints table (controlTables_mem witness table present))
        (fun table present => bytes table
          (controlTables_mem witness table present)) message control

/-- Every installed call is either an actual queue-handler row or a control call whose
dispatch succeeds on the observed registers of any running host. Control dispatch modifies
the actual host state, independently of later authentication of its complete outgoing snapshot. -/
theorem calls_run_or_queue
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels))
    (interface : ExtensionInterface (HostCallReceivers.availableFor includeVerify) resources)
    (constraints : witness.Constraints) (balanced : witness.BalancedChannel Channels.byteChannel.toRaw)
    (message : HostCallChip.Message (ZMod p)) (member : message ∈ HostLocalHandoff.calls witness) :
    (∃ row ∈ HostQueueOrder.activeRows (queueTables witness), message = call row) ∨
    (Word.toBitVec64 message.code ≠ SyscallKind.hintRead.code ∧
      ∀ (host : HostState), host.exitCode = none → ∀ (policy : HostPolicy), policy.characteristic = p →
      ∀ (context : HostReadContext),
        (context.register 5 = some (Word.toBitVec64 message.code) ∧
          context.register 10 = some (Word.toBitVec64 message.arg1) ∧
          context.register 11 = some (Word.toBitVec64 message.arg2)) →
        ∃ execution, host.run policy context = some execution ∧
          execution.result = Word.toBitVec64 message.result ∧ execution.effect.write = none) := by
  exact calls_run_or_queue_of_guarantees witness constraints (byte_guarantees witness interface constraints balanced) message member

/-- Keep the call clock with its queue observation, so order comparison retains event contents. -/
def stamped (message : HostCallChip.Message (ZMod p)) : Option (ℕ × HintQueue.Event) :=
  (project message).map fun event => (clkNat message.clk_high message.clk_low, event)

private theorem projection_of_split {Message Row Label : Type*}
    (safe : Message → Prop) (stamped : Message → Option Label) (call : Row → Message) (label : Row → Label)
    (messages control : List Message) (rows : List Row) (split : messages.Perm (rows.map call ++ control))
    (queue : ∀ row ∈ rows, safe (call row) ∧ stamped (call row) = some (label row))
    (controls : ∀ message ∈ control, safe message ∧ stamped message = none) :
    (∀ message ∈ messages, safe message) ∧
      (messages.filterMap stamped).Perm (rows.map label) := by
  constructor
  · intro message member
    rcases List.mem_append.mp (split.mem_iff.mp member) with queueMem | controlMem
    · obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp queueMem
      exact (queue row rowMem).1
    · exact (controls message controlMem).1
  · have projected := split.filterMap stamped
    have silent : control.filterMap stamped = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro message member
      exact (controls message member).2
    rw [List.filterMap_append, silent, List.append_nil, List.filterMap_map] at projected
    simp only [Function.comp_def] at projected
    have actual : rows.filterMap (fun row => stamped (call row)) = rows.map label := by
      apply List.filterMap_eq_map_iff_forall_eq_some.mpr
      intro row member
      exact (queue row member).2
    rwa [actual] at projected

/-- The complete installed receiver inventory excludes WRITE and projects to precisely the
physical queue-handler actions. No successful host execution is a premise. -/
theorem calls_projection_of_guarantees
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels))
    (constraints : witness.Constraints)
    (bytes : ∀ table ∈ witness.tables, table.ChannelGuarantees Channels.byteChannel.toRaw)
    (specs : ∀ table ∈ queueTables witness, table.Spec) :
    (∀ message ∈ HostLocalHandoff.calls witness, safe message) ∧
      ((HostLocalHandoff.calls witness).filterMap stamped).Perm
        ((HostQueueOrder.activeRows (queueTables witness)).map fun row =>
          (eventTime row, HostQueueHistory.event row)) := by
  apply projection_of_split safe stamped call (fun row => (eventTime row, HostQueueHistory.event row))
    _ _ _ (calls_split witness)
  · intro row member
    have facts := queue_projection row (rows_spec _ (queueTables_aligned witness) specs row member)
      (TransitionView.mem_readIndexedActiveRows.mp member).2
    refine ⟨facts.1, ?_⟩
    simp only [stamped, facts.2, Option.map_some, call_time]
  · intro message member
    have facts := control_calls_of_guarantees witness constraints bytes message member
    exact ⟨facts.1, by simp only [stamped, facts.2.1, Option.map_none]⟩

/-- A balanced local Byte provider supplies the seven-receiver queue projection. -/
theorem calls_projection
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels))
    (interface : ExtensionInterface (HostCallReceivers.availableFor includeVerify) resources)
    (constraints : witness.Constraints) (balanced : witness.BalancedChannel Channels.byteChannel.toRaw)
    (specs : ∀ table ∈ queueTables witness, table.Spec) :
    (∀ message ∈ HostLocalHandoff.calls witness, safe message) ∧
      ((HostLocalHandoff.calls witness).filterMap stamped).Perm
        ((HostQueueOrder.activeRows (queueTables witness)).map fun row =>
          (eventTime row, HostQueueHistory.event row)) :=
  calls_projection_of_guarantees witness constraints (byte_guarantees witness interface constraints balanced) specs

end SP1Clean.Soundness.HostQueueCallProjection
