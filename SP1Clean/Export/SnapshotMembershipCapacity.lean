module

public import SP1Clean.Export.OrderedRamCapacity
public import SP1Clean.Export.CheckedLedger
import SP1Clean.Export.FixedRamCapacity
import SP1Clean.Proofs.Completeness.OrderedMemoryRamCount
public import SP1Clean.Proofs.Completeness.SnapshotReadDirections

/-! # Physical capacity of the source and target snapshot memberships

The register reader pulls once per padded row. Each RAM reader pulls eight intervals
at the addresses of its word. The immutable bank contributes one site per fixed row.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.SnapshotMembership

open Circuit Air.Flat Semantics Machine Soundness TraceGen FormalModel.Shard
open WriteProbe WriteProbe.SparseBoundary Channels

/-- The immutable membership bank used by the source initializer or target checker. -/
@[expose] def bank (ctx : InstalledAssembly.Context) (closing ram : Bool) : StaticTable SP1Field (MembershipRow ram) :=
  if closing then MixedTargetMemory.targetMembers ctx.target.sail.memorySnapshot ram else members ctx.source.sail.memorySnapshot ram

/-- The exact raw channel of the snapshot bank, including the semantics of its fixed rows. -/
abbrev channel (ctx : InstalledAssembly.Context) (closing ram : Bool) := (bank ctx closing ram).channel.toRaw

/-- Stable names of the four endpoint memberships. -/
@[expose] def name (closing ram : Bool) : String :=
  if ram then SnapshotReadDirections.name closing else if closing then "sp1.native.target_registers" else "sp1.native.source_registers"

theorem channel_name (ctx : InstalledAssembly.Context) (closing ram : Bool) :
    (channel ctx closing ram).name = name closing ram := by
  cases closing <;> cases ram <;> first | rfl | change (ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name = _; rw [MemorySnapshot.registerTable]; rfl

private def site (k : String) (a : AbstractInteraction SP1Field) := a.channel.name == k

private theorem zero {I O : TypeMap} [ProvableType I] [ProvableType O] (c : FormalCircuitBase SP1Field I O) (k : String)
    (off : c.channels.all (fun ch => ch.name != k) = true) (i : Var I SP1Field) (n : ℕ) :
    ((c.main i).operations n).interactions.countP (site k) = 0 := by
  rw [List.countP_eq_length_filter,List.length_eq_zero_iff,List.filter_eq_nil_iff]
  intro a seen
  have h := c.channels_subset i n (List.mem_map_of_mem (f := AbstractInteraction.channel) seen)
  simpa [site] using List.all_eq_true.mp off a.channel h

private theorem lookup (m : ByteMemory) (closing : Bool) (i : Var Word SP1Field) (n : ℕ) :
    ((InitialMemoryLookup.main m (2^48) i (name closing true)).operations n).interactions.countP (site (name closing true)) = 1 := by
  have range (i : Var Word SP1Field) (n : ℕ) := zero WordRangeCheck.circuit.base (name closing true) (by cases closing <;> rfl) i n
  have cmp (i : Var LtOperationUnsigned.Inputs SP1Field) (n : ℕ) := zero LtOperationUnsigned.circuit.base (name closing true) (by cases closing <;> rfl) i n
  simp only [InitialMemoryLookup.main,LtOperationUnsigned.compareCircuit,LtOperationUnsigned.compareMain,
    FormalCircuit.toSubcircuit_interactions,circuit_norm,FormalAssertion.toSubcircuit_interactions,
    List.countP_append,range,cmp,List.countP_cons]
  simp [site,InitialMemoryLookup.membership,StaticTable.channel,circuit_norm]

private theorem word (m : ByteMemory) (closing : Bool) (i : Var Word SP1Field) (n : ℕ) :
    ((InitialMemoryRead.main m i (name closing true)).operations n).interactions.countP (site (name closing true)) = 8 := by
  have add (i : Var AddOperation.Inputs SP1Field) (n : ℕ) := zero AddOperation.circuit.base (name closing true) (by cases closing <;> rfl) i n
  simp only [InitialMemoryRead.main,circuit_norm,FormalAssertion.toSubcircuit_interactions,
    GeneralFormalCircuit.toSubcircuit_interactions,InitialMemoryLookup.circuitNamed,List.ofFn_succ,List.ofFn_zero,
    List.flatten_cons,List.flatten_nil,List.countP_append,lookup,add]

private theorem guarded (e : Expression SP1Field) (xs : List (AbstractInteraction SP1Field)) (k : String) :
    (xs.map (AbstractInteraction.guard e)).countP (site k) = xs.countP (site k) := by rw [List.countP_map]; rfl

private theorem ordered {I : TypeMap} [ProvableType I] (ram : Bool) (spec : MemoryMsg SP1Field → Prop)
    (c : GeneralFormalCircuit SP1Field I MemoryMsg) [Guarded.Supported c]
    (binds : ∀ i o d, c.Spec i o d → spec o) (canonical : ∀ r, spec r → MemoryBoundary.CanonicalSpec r)
    (cost : ℕ) (child : ∀ i n, ((c.main i).operations n).interactions.countP (site (name false ram)) = cost)
    (i : Var (OrderedMemoryProvider.RowInput I) SP1Field) (n : ℕ) :
    (((OrderedMemoryProvider.circuit SnapshotMemoryEnsemble.channelName spec c binds canonical).main i).operations n).interactions.countP
      (site (name false ram)) = cost := by
  have order (i : Var OrderedBoundary.Inputs SP1Field) (n : ℕ) :=
    zero (OrderedBoundary.circuit SnapshotMemoryEnsemble.channelName).base (name false ram) (by cases ram <;> rfl) i n
  have add (i : Var AddOperation.Inputs SP1Field) (n : ℕ) := zero AddOperation.circuit.base (name false ram) (by cases ram <;> rfl) i n
  change (((Guarded.main (OrderedMemoryProvider.activeCircuit SnapshotMemoryEnsemble.channelName spec c binds canonical) inferInstance i).operations n).interactions.countP _) = _
  rw [Guarded.main_interactions,guarded]
  simp only [OrderedMemoryProvider.activeCircuit,OrderedMemoryProvider.main,circuit_norm,GeneralFormalCircuit.toSubcircuit_interactions,
    FormalAssertion.toSubcircuit_interactions,List.countP_append,child,order,add,Nat.add_zero]

private def reader (ctx : InstalledAssembly.Context) (closing ram : Bool) : Component SP1Field :=
  if closing then MixedTargetMemory.checkComponent ctx.target.sail.memorySnapshot ram else source ctx.source.sail.memorySnapshot ram

private theorem profile (ctx : InstalledAssembly.Context) (closing ram : Bool) :
    (reader ctx closing ram).rowOperations.interactions.countP (site (name closing ram)) = if ram then 8 else 1 := by
  let target := ctx.target.sail.memorySnapshot
  cases closing <;> cases ram
  · apply ordered false _ _ _ _ 1
    intro i n
    simp [SnapshotRegisterProvider.circuit,SnapshotRegisterProvider.main,circuit_norm,site,StaticTable.channel,
      MemorySnapshot.registerTable,StaticTable.ofRows,Channels.memoryChannel,name]
  · apply ordered true _ _ _ _ 8
    intro i n
    have address (i : Var AddressOperation.Inputs SP1Field) (n : ℕ) := zero AddressOperation.circuit.base (name false true) rfl i n
    have read (i : Var Word SP1Field) (n : ℕ) : ((InitialMemoryRead.main ctx.source.sail.memorySnapshot.memory i "sp1.native.initial_memory").operations n).interactions.countP (site (name false true)) = 8 := word _ false i n
    simp only [SnapshotRamProvider.circuit,SnapshotRamProvider.main,circuit_norm,GeneralFormalCircuit.toSubcircuit_interactions,
      InitialMemoryRead.circuit,InitialMemoryRead.circuitNamed,List.countP_append,address,read]
    rfl
  · change (((Guarded.main (FinalRegisterCheck.activeCircuit target) (FinalRegisterCheck.guardSupported target) (varFromOffset FinalRegisterCheck.RowInput 0)).operations (size FinalRegisterCheck.RowInput)).interactions.countP _) = 1
    rw [Guarded.main_interactions,guarded]
    have changes (i : Var FinalMemoryChange.Inputs SP1Field) (n : ℕ) := zero (FinalMemoryChange.circuit false).base (name true false) rfl i n
    simp only [FinalRegisterCheck.activeCircuit,FinalRegisterCheck.main,FinalRegisterValue.circuit,FinalRegisterValue.main,
      circuit_norm,GeneralFormalCircuit.toSubcircuit_interactions,List.countP_cons,changes]
    rfl
  · change (((Guarded.main (FinalRamCheck.activeCircuit target) (FinalRamCheck.guardSupported target) (varFromOffset FinalRamCheck.RowInput 0)).operations (size FinalRamCheck.RowInput)).interactions.countP _) = 8
    rw [Guarded.main_interactions,guarded]
    have changes (i : Var FinalMemoryChange.Inputs SP1Field) (n : ℕ) := zero (FinalMemoryChange.circuit true).base (name true true) rfl i n
    have read (i : Var Word SP1Field) (n : ℕ) : ((InitialMemoryRead.main target.memory i "sp1.native.target_memory").operations n).interactions.countP (site (name true true)) = 8 := word _ true i n
    simp only [FinalRamCheck.activeCircuit,FinalRamCheck.main,FinalRamValue.circuit,FinalRamValue.main,InitialMemoryRead.circuitNamed,
      circuit_norm,GeneralFormalCircuit.toSubcircuit_interactions,FormalAssertion.toSubcircuit_interactions,List.countP_append,List.countP_cons,changes,Gadgets.Equality.main,read]
    rfl

/-- Exact number of sites, including disabled rows and all eight interval pulls of a RAM word. -/
@[expose] noncomputable def sites (ctx : InstalledAssembly.Context) (closing ram : Bool) (events : List ExecutionEvent)
    (mixed : List MixedCompiledRow) (packets : List WriteObservations.Packet) (data : ProverData SP1Field) (hint : ProverHint SP1Field) : ℕ :=
  let needed := !(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty
  let ts := terminals ctx.source.sail.memorySnapshot (MixedMemoryHistory.stream ctx.image ctx.source events mixed) (registerRequests needed) data hint
  WitnessGeneration.demandHeight (ts.filter (fun r => r.ram == ram)).length * (if ram then 8 else 1) + (bank ctx closing ram).height

/-- Registry declaration shared by the immutable provider and its reader. -/
theorem registered (ctx : InstalledAssembly.Context) (closing ram : Bool) :
    channel ctx closing ram ∈ (NativeShard.assembly ctx).channels := by
  cases closing <;> cases ram
  · exact List.mem_of_getElem? (i := 25) rfl
  · exact List.mem_of_getElem? (i := 26) rfl
  · exact List.mem_of_getElem? (i := 45) rfl
  · exact List.mem_of_getElem? (i := 46) rfl

private theorem reader_registered (ctx : InstalledAssembly.Context) (closing ram : Bool) :
    reader ctx closing ram ∈ (NativeShard.assembly ctx).tables := by
  cases closing
  · apply List.mem_of_mem_take (i := 3)
    rw [OrderedGaps.original_prefix]
    cases ram <;> simp [reader,source,OrderedGaps.originalComponents,OrderedGaps.sourceIds,SnapshotMemoryEnsemble.viewFor]
  · exact List.mem_of_getElem? (SnapshotClients.registered ctx .check ram)

private theorem reader_width (ctx : InstalledAssembly.Context) (closing ram : Bool) :
    (reader ctx closing ram).channelWidth (channel ctx closing ram) = if ram then 8 else 1 := by
  rw [(NativeShard.assembly ctx).channelWidth_eq_countP (reader_registered ctx closing ram) (registered ctx closing ram),
    Component.interactions_eq,channel_name]
  exact profile ctx closing ram

private theorem fixed_width {I : TypeMap} [ProvableType I] (t : StaticTable SP1Field I) (fit) :
    (t.component fit).channelWidth t.channel.toRaw = 1 := by
  simp [Component.channelWidth,Component.interactionsWith_eq,Component.rowOperations,StaticTable.component,StaticTable.provider,circuit_norm]

private theorem fixed_bound {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (run : AdmissibleExecution ctx.limits SP1Prime ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (closing ram : Bool) :
    (bank ctx closing ram).height ≤ 2^30 := by
  have ceiling : ctx.limits.boundaryBytes ≤ 2^29+124 := preset.2.2.2.2.2.2.2.2.2.1
  cases closing <;> cases ram
  · change 2 ^ Nat.clog 2 (ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).length ≤ _
    rw [MemorySnapshot.registerTable_length]; decide
  · exact (run.endpoint_ram_capacity ceiling ctx.source (by simp) _).1
  · change 2 ^ Nat.clog 2 (ctx.target.sail.memorySnapshot.registerTable (p := SP1Prime)).length ≤ _
    rw [MemorySnapshot.registerTable_length]; decide
  · exact (run.endpoint_ram_capacity ceiling ctx.target (by simp) _).1

/-- The generated reader and counted provider pay every physical occurrence in registry order. -/
theorem generated {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (run : AdmissibleExecution ctx.limits SP1Prime ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet) (closing ram : Bool) :
    let native := run.mono (InstalledAssembly.nativeBounds preset)
    let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
    let c := WriteMixedFixedResources.client native routed data hint keys closing ram
    let p := WriteMixedFixedResources.provider native routed data hint keys closing ram
    CheckedLedger (c.interactionsWith (channel ctx closing ram) ++ p.interactionsWith (channel ctx closing ram))
      (sites ctx closing ram events mixed packets data hint) := by
  intro native keys c p
  let ch := channel ctx closing ram
  let cost := if ram then 8 else 1
  let ts := terminals ctx.source.sail.memorySnapshot (MixedMemoryHistory.stream ctx.image ctx.source events mixed) keys data hint
  let n := WitnessGeneration.demandHeight (ts.filter (fun r => r.ram == ram)).length
  have valid := WriteMixedFixedResources.funded native routed data hint keys closing ram
  have clientHeight : c.length = n := by
    cases closing
    · exact initialTable_length _ _ _ _ _
    · exact MixedTargetMemory.checkTable_length _ _ _ _ _ _
  have cwidth : c.component.channelWidth ch = cost := by
    have comp : c.component = reader ctx closing ram := by cases closing <;> cases ram <;> rfl
    rw [comp]
    exact reader_width ctx closing ram
  have pwidth : p.component.channelWidth ch = 1 := by
    cases closing <;> cases ram <;> exact fixed_width _ _
  have pHeight : p.length = (bank ctx closing ram).height := valid.2.2.1
  have registers := (terminal_native_heights native routed (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty) data hint).1
  have touched := OrderedGaps.touched_height run preset routed
  have small : n * cost ≤ 2^22 * 8 := by
    cases ram
    · change _ * 1 ≤ _; exact (Nat.mul_le_mul registers (by decide : 1 ≤ 8)).trans (by decide)
    · change WitnessGeneration.demandHeight (((terminals _ _ (registerRequests _) _ _).filter _).length) * 8 ≤ _
      rw [ram_count_eq _ _ _ (MixedMemoryHistory.addresses_in_layout native routed) data hint]
      exact Nat.mul_le_mul_right 8 touched
  apply CheckedLedger.of_size_lt
  · change (c.interactionsWith ch ++ p.interactionsWith ch).length = n * cost + _
    rw [List.length_append,Table.interactionsWith_length,Table.interactionsWith_length,clientHeight,pHeight,cwidth,pwidth,Nat.mul_one]
  · exact (Nat.add_le_add small (fixed_bound run preset closing ram)).trans_lt (by decide)
  · intro msg
    rw [balanceOf_append,add_comm,← balanceOf_append]
    exact valid.2.2.2 msg

end SP1Clean.Export.NativeShard.SpatialReads.SnapshotMembership
