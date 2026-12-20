module

public import SP1Clean.Export.NativeQueuePrepend
public import SP1Clean.Soundness.HostQueueHistory
public import SP1Clean.Export.NativeSyscallReplay
import SP1Clean.Export.NativeWriteCallCoverage
import SP1Clean.Soundness.HostHintReadLocalExecution
import SP1Clean.Soundness.HostQueueCurrent

/-! # Native HINT_READ and HINT_LEN records, clocks and memory permissions -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore HostHintReadCPU HostHintReadLocal WriteSourceRegistry HostHintQueue
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- Actual HINT handler pulls authenticate the node and the terminal word of the
current node in the unique persistent store, for either original HINT opcode. -/
theorem native_hint_records (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {store : Store} (stored : PersistentQueue w store) {q : HostQueueOrder.Row (p := SP1Prime)}
    (live : q ∈ HostQueueOrder.activeRows (queueTables (nativeHost w))) : HostQueueHistory.Records store q := by
  obtain ⟨ns,ws⟩ := native_host_reads checked fit raw stored
  exact HostQueueHistory.records_of_pulls (nativeHost w) store (fun n m => (ns n m).2) (fun r m => (ws r m).2) q live

/-- Distinct original CPU call clocks separate all active HINT_READ handlers. -/
theorem native_hint_handler_clocks (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    ((HostHintReadCoverage.activeEnvs (handlerTable (nativeHost w)) (handlerTable (nativeHost w)).data).map
      HostHintReadPartition.callClock).Nodup := by
  let host := nativeHost w
  have h := native_replay_inputs w checked fit raw
  have valid := HostHintQueueBoundary.projected_constraints _ (HostFinalMemory.baseWitness_constraints _
    (HostObserved.baseWitness_constraints _ h.checked))
  have unique := HostLocalCore.hostCalls_clocks_nodup_of_orderingChannels host valid h.cpu
  have full := ((native_cpu_calls w checked fit raw).map HostCallLedger.clock).nodup_iff.mp unique
  rw [List.map_append] at full
  have original := (List.nodup_append.mp full).1
  apply HostHintReadHandoff.callClock_nodup_of_receiver
  exact ReceiverView.tableMessages_keys_nodup _ _ (HostLocalHandoff.receiverTables_aligned host) _ original 0 (by decide)

/-- Checked shared word tables give the whole concrete HINT_READ and every padded RAM
transfer from a represented head. Immutable words, unique handler clocks and all writable
bytes follow from the complete verifier, including when the head was first allocated by WRITE. -/
theorem native_hint_read_run (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {store : Store} (stored : PersistentQueue w store) {row : SyscallInstrsChip.Inputs SP1Field} {env : Environment SP1Field}
    (matched : QueueMatches w row (none,env)) {c : GroundingCarrier (cpuBoundary w)} {valid : image.Valid}
    {i : Fin c.ordered.length} {current : ExecutionState} (cut : SyscallReplay valid c i row current)
    (head : Represents store (Address.toNat (HostHintReadCoverage.input env).previous.head) current.host.io.hints) :
    let input := HostHintReadCoverage.input env
    ∃ bytes rest, current.host.io.hints = bytes :: rest ∧ Represents store (Address.toNat input.next.head) rest ∧
      current.host.run (FormalModel.Shard.policy SP1Prime image) (.ofSail current.sail) = some (HostHintReadChip.execution input current.host bytes rest) ∧
      ((wordsAt (cpuBoundary w).data (cpuWords w) (.syscall row)).map HintReadWrites.produced).Perm
        (wordWrites (Address.toNat input.span.start) bytes) := by
  let host := nativeHost w
  let input := HostHintReadCoverage.input env
  have h := native_replay_inputs w checked fit raw
  have validHost := HostHintQueueBoundary.projected_constraints _ (HostFinalMemory.baseWitness_constraints _
    (HostObserved.baseWitness_constraints _ h.checked))
  have interface := GroundingResources.sourceInterface (p := SP1Prime) source.host.io.hints
    (FinalMemoryChecks.checkTables target.sail.memorySnapshot)
  have shared : (handlerTable host).data = host.data := host.same_data _ (handlerTable_mem host)
  have selected := (handler_mem_queue host env).mp matched.1
  rw [← shared] at selected
  have specs := native_host_queue_specs checked fit raw stored
  have cursor : host.BalancedChannel HintReadWordChip.stateChannel.toRaw := by
    change BalancedInteractions ((hostWitness (supervisor (observed w))).interactionsWith _)
    exact Eq.mpr (congrArg BalancedInteractions (host_protocol_ledger (supervisor (observed w)) _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) h.cursor
  have pulls := (native_host_reads checked fit raw stored).2
  have wordGuarantees := host.channelGuarantees_of_authenticated_pulls wordChannel (fun r m => (pulls r m).1)
  have steps := word_steps_of_guarantees host validHost
    (fun t m => native_host_bytes w checked fit raw t (wordTables_mem host t m))
    (fun t m => wordGuarantees.2 t (wordTables_mem host t m))
  have bound (r : HintReadCoverage.Row (p := SP1Prime)) (mr : r ∈ cpuWords w) :
      2^16 ≤ Address.toNat (HintReadCoverage.rowInput r).address := by
    have legal := (word_access _ h.checked h.bytes r mr).ram.1
    change 2^16 ≤ Word.toNat (Address.asWord (HintReadCoverage.rowInput r).address) at legal
    rwa [Address.toNat_asWord] at legal
  have permissions := word_permission_policy_of_lower host (HostQueueCurrent.source_permission_pulls source)
    (HostQueueCurrent.source_membership_silent image source) validHost (native_permission_balance fit raw _ (Or.inl rfl))
    (native_permission_balance fit raw _ (Or.inr rfl)) steps bound
  have records := native_hint_records checked fit raw stored matched.1
  have same : HostCallChip.message row = input.call := matched.2
  have regs := cut.registers
  rw [same] at regs
  obtain ⟨bytes,rest,hints,after,ran,words⟩ := HostHintReadPartition.run_of_shared_tables
    (handlerTable host) (handlerTable_component host) (validHost _ (handlerTable_mem host)) (specs _ (List.mem_cons_self ..))
    (wordTables host) (wordTables_aligned host) steps env selected (native_hint_handler_clocks checked fit raw)
    (cursor_balanced_of_balancedChannel host interface cursor) current.host store head records.1 records.2
    (fun r mr _ => (pulls _ (consumer_pull_mem host r mr)).2) cut.running (FormalModel.Shard.policy SP1Prime image)
    (.ofSail current.sail) permissions regs.1 regs.2.1 regs.2.2
  refine ⟨bytes,rest,hints,after,ran,?_⟩
  change ((wordsAt (cpuBoundary w).data (TransitionView.readIndexedActiveRows _ _ (wordTables host)) (.syscall row)).map _).Perm _
  rw [wordsAt_tables]
  have stamp : cpuClock (cpuBoundary w).data (.syscall row) = HostHintReadPartition.callClock env :=
    congrArg (fun m : HostCallChip.Message SP1Field => (m.clk_high,m.clk_low)) same
  rw [stamp]
  exact words

/-- The two real HINT_LEN selectors read the length of the current persistent queue's
head on the actual incoming host, including the empty sentinel and a zero-length node. -/
theorem native_hint_length_run (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {store : Store} (stored : PersistentQueue w store) {row : SyscallInstrsChip.Inputs SP1Field} {empty : Bool} {env : Environment SP1Field}
    (matched : QueueMatches w row (some empty,env)) {c : GroundingCarrier (cpuBoundary w)} {valid : image.Valid}
    {i : Fin c.ordered.length} {current : ExecutionState} (cut : SyscallReplay valid c i row current)
    (head : Represents store (Address.toNat (valueFromOffset HostHintLengthChip.Inputs 0 env).previous.head) current.host.io.hints) :
    let input := valueFromOffset HostHintLengthChip.Inputs 0 env
    current.host.run (FormalModel.Shard.policy SP1Prime image) (.ofSail current.sail) = some (HostHintLengthChip.execution input current.host) := by
  have physical := HostQueueOrder.rows_spec _ (queueTables_aligned (nativeHost w))
    (native_host_queue_specs checked fit raw stored) _ matched.1
  have spec := HostQueueOrder.length_active_spec empty env physical (TransitionView.mem_readIndexedActiveRows.mp matched.1).2
  have same : HostCallChip.message row = (valueFromOffset HostHintLengthChip.Inputs 0 env).call := matched.2
  have regs := cut.registers
  rw [same] at regs
  exact HostHintLengthChip.run_of_spec empty _ spec current.host store head
    (native_hint_records checked fit raw stored matched.1) cut.running _ _ regs.1 regs.2.1 regs.2.2

end SP1Clean.Export.WriteObservationAssembly
