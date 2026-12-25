module

public import SP1Clean.Export.SpatialRetainedLedgers
import SP1Clean.Export.WriteJointObservation

/-! # Channel scope of the retained HINT and WRITE handoffs

These observer and host protocols have no sites in the physical Memory and packet
tables replaced by spatial installation. Their original occurrences therefore
survive at the same payloads and multiplicities.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Machine Semantics Soundness TraceGen FormalModel.Shard
open WriteObservationAssembly WriteProbe SnapshotMemoryEnsemble

/-- HINT, control and WRITE handoffs already funded on the original physical observer. -/
inductive RetainedProtocol where
  | hintNode | hintWord | hintTransfer | permission | hostExit
  | queueTicket | slice | hintSnapshot | record | request | octets
  | block | allocationCursor | contents | wordCursor
  | hintState
  | commit (deferred : Bool)
  deriving DecidableEq

/-- The registered protocol at its native Clean field and payload type. -/
@[expose] def RetainedProtocol.channel : RetainedProtocol → RawChannel SP1Field
  | .hintNode => HostHintQueue.nodeChannel.toRaw
  | .hintWord => HostHintQueue.wordChannel.toRaw
  | .hintState => HostHintQueue.stateChannel.toRaw
  | .hintTransfer => HintReadWordChip.stateChannel.toRaw
  | .permission => WritePermissionProvider.channel.toRaw
  | .hostExit => HostExitBoundary.channel.toRaw
  | .queueTicket => WriteEffects.queueEffectChannel.toRaw
  | .slice => WriteEffects.sliceChannel.toRaw
  | .hintSnapshot => HostHintSnapshot.channel.toRaw
  | .record => WriteEffects.recordChannel.toRaw
  | .request => WriteEffects.requestChannel.toRaw
  | .octets => WriteEffects.octetsChannel.toRaw
  | .block => WriteEffects.blockChannel.toRaw
  | .allocationCursor => WriteAllocation.cursorChannel.toRaw
  | .contents => WriteAllocation.contentsChannel.toRaw
  | .wordCursor => WriteAllocation.Words.cursorChannel.toRaw
  | .commit d => (HostCommitChip.stateChannel d).toRaw

/-- All transferred protocols in the order used by the release compiler. -/
@[expose] def RetainedProtocol.all : List RetainedProtocol :=
  [.hintNode,.hintWord,.hintTransfer,.permission,.hostExit,.queueTicket,.slice,.hintSnapshot,.record,.request,.octets,
   .block,.allocationCursor,.contents,.wordCursor,.commit false,.commit true,.hintState]

/-- Zero-based channel position in the original public observer. -/
@[expose] def RetainedProtocol.observerIndex : RetainedProtocol → Nat
  | .hintNode => 36 | .hintWord => 35 | .hintTransfer => 34 | .permission => 21 | .hostExit => 38
  | .queueTicket => 12 | .slice => 13 | .hintSnapshot => 10 | .record => 8 | .request => 6 | .octets => 7
  | .block => 14 | .allocationCursor => 16 | .contents => 17 | .wordCursor => 18
  | .commit false => 39 | .commit true => 40
  | .hintState => 37

/-- Every retained handoff occupies its indicated physical registry position. -/
theorem RetainedProtocol.observer_slot (ctx : InstalledAssembly.Context) (k : RetainedProtocol) :
    (observer ctx).channels[k.observerIndex]? = some k.channel := by
  cases k <;> first | rfl | rename_i d; cases d <;> rfl

/-- The two cumulative counters, retired-event counter, fixed source and ordered gap
occupy the five channel positions ahead of every original observer registration. -/
theorem RetainedProtocol.cumulative_slot (ctx : InstalledAssembly.Context) (k : RetainedProtocol) :
    (withCumulativeResources ctx).channels[5 + k.observerIndex]? = some k.channel := by
  cases k <;> first | rfl | rename_i d; cases d <;> rfl

/-- All retained handoffs are distinct from the physical Byte protocol. -/
theorem RetainedProtocol.not_byte (k : RetainedProtocol) : k.channel ≠ (Channels.byteChannel (p := SP1Prime)).toRaw :=
  ne_of_apply_ne RawChannel.name (by cases k <;> first | decide | rename_i d; cases d <;> decide)

private def names := [(Channels.syscallChannel (p := SP1Prime)).name,
  (Channels.publicValuesChannel (p := SP1Prime)).name,(HostRamAccessChip.channel (p := SP1Prime)).name,
  (WriteEffects.cursorChannel (p := SP1Prime)).name,(WriteEffects.positionChannel (p := SP1Prime)).name,
  (InstructionReceipt.channel (p := SP1Prime)).name,(SP1Clean.OrdinaryObservation.stateChannel (p := SP1Prime)).name] ++
    RetainedProtocol.all.map (fun k => k.channel.name)

private theorem named (k : RetainedProtocol) : k.channel.name ∈ names := by
  have listed : k ∈ RetainedProtocol.all := by cases k <;> first | decide | rename_i d; cases d <;> decide
  exact List.mem_append_right _ (List.mem_map_of_mem listed)

private def separateFromProtocols (xs : List String) := names.all fun n => !(xs.contains n)

private theorem outside {ch : RawChannel SP1Field} (known : ch.name ∈ names) (c : Component SP1Field)
    (separate : separateFromProtocols (c.circuit.channels.map RawChannel.name) = true) : ch ∉ c.circuit.channels :=
  fun used => by
    have absent := List.all_eq_true.mp separate ch.name known
    rw [List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)] at absent
    contradiction

private theorem scope_of_name (ctx : InstalledAssembly.Context) {ch : RawChannel SP1Field} (known : ch.name ∈ names) :
    RetainedLedger ctx ch where
  original id := by
    cases id <;> apply outside known
    case registers =>
      change separateFromProtocols ((ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name :: _) = true
      rw [MemorySnapshot.registerTable]
      rfl
    all_goals rfl
  finals c used := by
    simp only [OrderedGaps.finalComponents,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> apply outside known <;> rfl
  gap := by
    intro equal
    subst ch
    exact (by decide : (OrderedMemoryGap.channel (p := SP1Prime)).toRaw.name ∉ names) known
  clients role ram := by
    cases role <;> cases ram <;> apply outside known
    all_goals first | rfl | change separateFromProtocols [(ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name] = true
    rw [MemorySnapshot.registerTable]
    rfl
  packet c used := by
    simp only [packetComponents,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl <;> apply outside known <;> rfl
  added c used := by
    simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> apply outside known
    all_goals
      change separateFromProtocols ((QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name :: _) = true
      rw [QuietOpening.source,ByteMemory.wordTable]
      rfl

/-- Rebuilding the snapshot and packet tables preserves all original HINT and WRITE handoffs. -/
theorem RetainedProtocol.scope (ctx : InstalledAssembly.Context) (k : RetainedProtocol) : RetainedLedger ctx k.channel :=
  scope_of_name ctx (named k)

/-- The generic routing byte and the public-values bus used by both commitment banks preserve their
original occurrences when the compiler rebuilds snapshot and packet rows. -/
theorem ecall_retained (ctx : InstalledAssembly.Context) :
    RetainedLedger ctx (Channels.syscallChannel (p := SP1Prime)).toRaw ∧
    RetainedLedger ctx (Channels.publicValuesChannel (p := SP1Prime)).toRaw :=
  ⟨scope_of_name ctx List.mem_cons_self, scope_of_name ctx (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- The host access handoff on HINT_READ words survives rebuilding the snapshot and WRITE tables. -/
theorem hostRam_retained (ctx : InstalledAssembly.Context) :
    RetainedLedger ctx (HostRamAccessChip.channel (p := SP1Prime)).toRaw :=
  scope_of_name ctx (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Spatial replacement leaves the two original chronological WRITE walks intact. -/
theorem writePositions_retained (ctx : InstalledAssembly.Context) :
    RetainedLedger ctx (WriteEffects.cursorChannel (p := SP1Prime)).toRaw ∧
    RetainedLedger ctx (WriteEffects.positionChannel (p := SP1Prime)).toRaw :=
  ⟨scope_of_name ctx (by decide),scope_of_name ctx (by decide)⟩

/-- Both ordinary instruction protocols survive the spatial replacement. -/
theorem ordinary_retained (ctx : InstalledAssembly.Context) :
    RetainedLedger ctx (InstructionReceipt.channel (p := SP1Prime)).toRaw ∧
    RetainedLedger ctx (SP1Clean.OrdinaryObservation.stateChannel (p := SP1Prime)).toRaw :=
  ⟨scope_of_name ctx (by decide),scope_of_name ctx (by decide)⟩

end SP1Clean.Export.NativeShard.SpatialReads
