import SP1Clean.Export.BootExecution
import SP1Clean.Export.PrivateHintSource
import SP1Clean.Native.Operations.PrivateHintNodes

/-! # Private hint-word ports from the installed boot witness

The complete 130-table assembly retains the original source-word provider.
Its physical multiplicities can be moved to the bounded private queue without
changing any message balance or forgetting the public prefix of the boot input.
-/

namespace SP1Clean.Export.BootExecution
open Circuit Air.Flat Semantics Semantics.HintQueue FormalModel Shard HostHintQueue PrivateSource
open NativeShard.SpatialReads
private abbrev Fp := ZMod SP1Prime

attribute [local irreducible] NativeShard.SpatialReads.assembly WriteSourceRegistry.base
  WriteSourceRegistry.withSources Payload.assembly sourceWord

private theorem endpointSlotAt (ctx : InstalledAssembly.Context) (id : WriteMixedFixedResources.Index)
    (bank : ∃ tag, id = .hint tag ∨ id = .check tag ∨ id = .final tag) :
    (Payload.assembly ctx).tables[WriteMixedFixedResources.position id]? =
      some (WriteMixedFixedResources.component ctx.image ctx.source ctx.target id) := by
  obtain ⟨tag,bank⟩ := bank
  let i := WriteMixedFixedResources.position id
  let provider := WriteMixedFixedResources.component ctx.image ctx.source ctx.target id
  let finish := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  have base := WriteMixedFixedResources.registered_at ctx.image ctx.source ctx.target finish id
  change (WriteSourceRegistry.base ctx.image ctx.source ctx.target finish).tables[i]? = some provider at base
  have bounds : 86 ≤ i ∧ i < 98 := by rcases bank with rfl | rfl | rfl <;> cases tag <;> decide
  have spatial := spatial_component_at ctx ⟨i, bounds.2⟩ (show 3 ≤ i by omega)
  change (NativeShard.SpatialReads.assembly ctx).tables[i]? = _ at spatial
  rw [WriteSourceRegistry.tables_eq, List.getElem?_mapIdx, base, Option.map_some] at spatial
  have intact : (NativeShard.SpatialReads.assembly ctx).tables[i]? = some provider := by
    refine spatial.trans ?_
    rcases bank with rfl | rfl | rfl <;> cases tag <;> rfl
  rw [(Payload.appended ctx).tables]
  change (((Payload.prior ctx).tables.mapIdx (Payload.decorate ctx) ++ Payload.extra ctx)[i]?) = _
  rw [List.getElem?_append_left (by rw [List.length_mapIdx,HintPeaks.table_count]; omega),
    List.getElem?_mapIdx]
  have old : (Payload.prior ctx).tables[i]? = some provider := by
    rw [Payload.retains ctx (by omega)]
    change (((((HostResources.base ctx).tables.set 106 _) ++ _).set 63 _)[i]?) = _
    rw [List.getElem?_set_ne (by omega),
      List.getElem?_append_left (by rw [List.length_set,withEventCounter_count]; omega),
      List.getElem?_set_ne (by omega)]
    change ((((NativeShard.SpatialReads.assembly ctx).tables.set 6 _ ++ _)[i]?)) = _
    rw [List.getElem?_append_left (by rw [List.length_set,NativeShard.SpatialReads.table_count]; omega),
      List.getElem?_set_ne (by omega),intact]
  rw [old,Option.map_some]
  rcases bank with rfl | rfl | rfl <;> cases tag <;> rfl

/-- The actual private-input word publisher in the complete production verifier. -/
def hintSourceSlot (ctx : InstalledAssembly.Context) :
    TableSlot (Payload.assembly ctx).tables (sourceWord ctx.source.host.io.hints) :=
  TableSlot.ofGetElem? (endpointSlotAt ctx (.hint true) ⟨true, Or.inl rfl⟩)

/-- The actual initial node publisher used by the HINT_LEN and HINT_READ handlers. -/
def hintNodeSlot (ctx : InstalledAssembly.Context) :
    TableSlot (Payload.assembly ctx).tables (HostHintQueue.source ctx.source.host.io.hints) :=
  TableSlot.ofGetElem? (endpointSlotAt ctx (.hint false) ⟨false, Or.inl rfl⟩)

/-- The register or RAM membership provider installed at the outgoing boundary. -/
def targetMemorySlot (ctx : InstalledAssembly.Context) (ram : Bool) :
    let t := TraceGen.MixedTargetMemory.targetMembers ctx.target.sail.memorySnapshot ram
    TableSlot (Payload.assembly ctx).tables (t.component (TraceGen.MixedTargetMemory.targetMembers_fit _ ram)) :=
  TableSlot.ofGetElem? (endpointSlotAt ctx (.final ram) ⟨ram, Or.inr (Or.inr rfl)⟩)

/-- The physical client of each outgoing membership bank, at position 94 or 95. -/
def targetCheckSlot (ctx : InstalledAssembly.Context) (ram : Bool) :
    TableSlot (Payload.assembly ctx).tables (TraceGen.MixedTargetMemory.checkComponent ctx.target.sail.memorySnapshot ram) :=
  TableSlot.ofGetElem? (endpointSlotAt ctx (.check ram) ⟨ram,Or.inr (Or.inl rfl)⟩)

/-- The initial suffix-count and byte-total publisher, including the zero pointer. -/
def hintSuffixSlot (ctx : InstalledAssembly.Context) :
    TableSlot (Payload.assembly ctx).tables (HintNodeOccupancy.source ctx.source.host.io.hints) := by
  apply TableSlot.ofGetElem? (i := 123)
  rw [(Payload.appended ctx).tables]
  change (((Payload.prior ctx).tables.mapIdx (Payload.decorate ctx) ++ Payload.extra ctx)[123]?) = _
  rw [List.getElem?_append_left (by rw [List.length_mapIdx,HintPeaks.table_count]; decide),List.getElem?_mapIdx]
  have size : (HintPeaks.marked ctx).tables.length = 123 := by
    change ((HintPeaks.prior ctx).tables.set _ _).length = _
    rw [List.length_set,HostResources.allocation_table_count]
  change (((HintPeaks.assembly ctx).tables[123]?).map _) = _
  rw [(HintPeaks.appended ctx).tables,List.getElem?_append_right (by omega),size]
  rfl

variable {c : BootClaim}

/-- Project the installed source table to a fixed public port budget. Its opening
includes the public FIFO prefix and the complete external suffix, including unread hints. -/
def Witness.hintSource (w : Witness c) (nodes bytes count : Nat) : SourcePorts nodes bytes count Fp :=
  let t := (hintSourceSlot (context c w.hints w.target)).table w.rows
  (pack nodes bytes (c.publicInputs.hints ++ w.hints), StaticTable.packPorts WordRecord count t)

/-- Every accepted boot witness gives a valid bounded opening with the original
provider's exact signed balance on each word. -/
theorem Witness.hintSource_checked (w : Witness c) (checked : w.check = true) {nodes bytes count : Nat}
    (room : Fits nodes bytes (c.publicInputs.hints ++ w.hints))
    (space : ((hintSourceSlot (context c w.hints w.target)).table w.rows).table.length ≤ count) :
    let x := w.hintSource nodes bytes count
    let t := (hintSourceSlot (context c w.hints w.target)).table w.rows
    (sourceCircuit nodes bytes count).Spec x ∧ PrivateSource.hints x.1 = c.publicInputs.hints ++ w.hints ∧
      ∀ key, balanceOf (x.2.toList.map fun e => wordChannel.emittedValue e.2 e.1) key =
        balanceOf (t.interactionsWith wordChannel.toRaw) key := by
  intro x t
  let ctx := context c w.hints w.target
  let slot := hintSourceSlot ctx
  have native := (Payload.checkExecution_iff ctx w.rows w.events).mp (Bool.and_eq_true_iff.mp checked).2
  have result := ofNative_checked (c.publicInputs.hints ++ w.hints) room t
    (slot.table_component w.rows) (slot.table_constraints w.rows native.2.1) space
  exact ⟨result.1,hints_pack room,result.2⟩

/-- Each funded node on the installed port passes the private lookup on the very
same queue as the boot witness's word publications. This covers every signed
weight and includes nodes whose buffer has zero length. -/
theorem Witness.hintNodes_checked (w : Witness c) (checked : w.check = true) {nodes bytes : Nat}
    (room : Fits nodes bytes (c.publicInputs.hints ++ w.hints)) (wordCount : Nat) :
    let slot := hintNodeSlot (context c w.hints w.target)
    let q := (w.hintSource nodes bytes wordCount).1
    ∀ e ∈ StaticTable.payloadPorts NodeRecord (slot.table w.rows), e.2 ≠ 0 → (nodeLookup nodes bytes).Spec (q,e.1) := by
  intro slot q
  let ctx := context c w.hints w.target
  let xs := c.publicInputs.hints ++ w.hints
  have physical := (Payload.checkExecution_iff ctx w.rows w.events).mp (Bool.and_eq_true_iff.mp checked).2
  have ports := (sourceTable xs).payloadPorts_checked nodeChannel (fun r h _ => (sourceTable_sound xs r h).1)
    (source_height_lt_uint64 xs) (slot.table w.rows) (slot.table_component w.rows) (slot.table_constraints w.rows physical.2.1)
  have same : PrivateSource.hints q = xs := hints_pack room
  intro e mem paid
  have member := ports.1 e mem paid
  have small := ((sourceTable_spec xs e.1).mp member).1
  exact (nodeLookup_spec q e.1 (same ▸ small)).mpr ⟨valid_pack room, same ▸ member⟩

/-- Check that all buffers and the original word inventory fit before allocating port vectors. -/
def Witness.hasHintCapacity (w : Witness c) (nodes bytes count : Nat) : Bool :=
  let xs := c.publicInputs.hints ++ w.hints
  xs.length ≤ nodes && xs.all (fun b => b.length ≤ bytes) &&
    ((hintSourceSlot (context c w.hints w.target)).table w.rows).length ≤ count

theorem Witness.hasHintCapacity_iff (w : Witness c) {nodes bytes count : Nat} :
    w.hasHintCapacity nodes bytes count = true ↔ Fits nodes bytes (c.publicInputs.hints ++ w.hints) ∧
      ((hintSourceSlot (context c w.hints w.target)).table w.rows).length ≤ count := by
  simp only [hasHintCapacity,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Fits]

/-- Extract the actual publications when the entire FIFO and physical ledger fit. -/
def Witness.hintSource? (w : Witness c) (nodes bytes count : Nat) : Option (SourcePorts nodes bytes count Fp) :=
  if w.hasHintCapacity nodes bytes count then some (w.hintSource nodes bytes count) else none

/-- A successful extraction gives the exact bounded source certified by the boot witness. -/
theorem Witness.hintSource?_eq_some_iff (w : Witness c) {nodes bytes count : Nat}
    (x : SourcePorts nodes bytes count Fp) :
    w.hintSource? nodes bytes count = some x ↔ Fits nodes bytes (c.publicInputs.hints ++ w.hints) ∧
      ((hintSourceSlot (context c w.hints w.target)).table w.rows).length ≤ count ∧
      w.hintSource nodes bytes count = x := by
  simp [hintSource?,apply_ite (fun o => o = some x),hasHintCapacity_iff,and_assoc]

/-- The existing release resource limits suffice for complete extraction and native
reconstruction for every accepted boot. Smaller allocations use the exact fit test above. -/
theorem Witness.hintSource_capacity (w : Witness c) (checked : w.check = true)
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    InRange (c.publicInputs.hints ++ w.hints) ∧
      (w.hintSource? c.limits.liveHints c.limits.liveHintBytes
        (2 ^ Nat.clog 2 ((c.limits.boundaryBytes - 125) / 8))).isSome = true := by
  let xs := c.publicInputs.hints ++ w.hints
  have exec := (w.execution_of_check checked).1.1.1
  have fit := exec.boundaryBounds.1
  have hn : xs.length ≤ c.limits.liveHints := fit .liveHints
  have hb : (xs.map List.length).sum ≤ c.limits.liveHintBytes := fit .liveHintBytes
  have room : Fits c.limits.liveHints c.limits.liveHintBytes xs :=
    ⟨hn,fun b mem => (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) mem)).trans hb⟩
  have nmax : c.limits.liveHints ≤ SP1Prime - 1 := preset.2.2.2.2.2.1
  have bmax : c.limits.liveHintBytes ≤ SP1Prime - 1 := preset.2.2.2.2.2.2.1
  have psmall : SP1Prime < 2^31 := by decide
  refine ⟨show xs.length + (xs.map List.length).sum < 2^48 by omega, ?_⟩
  have ceiling : c.limits.boundaryBytes ≤ 2^29+124 := preset.2.2.2.2.2.2.2.2.2.1
  have capacity := exec.fixed_hint_capacity (ceiling.trans (by decide))
  let slot := hintSourceSlot (context c w.hints w.target)
  have physical := (slot.table w.rows).fixed_rows_match
  rw [slot.table_component] at physical
  unfold sourceWord at physical
  have height : (slot.table w.rows).table.length = (sourceWordInventory (p := SP1Prime) xs).height := physical.1
  exact Option.isSome_iff_exists.mpr ⟨_,(w.hintSource?_eq_some_iff _).mpr
    ⟨room,height.trans_le capacity.2.2.2.2.1,rfl⟩⟩

end SP1Clean.Export.BootExecution
