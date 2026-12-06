import SP1Clean.Export.BootExecution
import SP1Clean.Export.PrivateHintSource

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

private theorem source_at (ctx : InstalledAssembly.Context) :
    (Payload.assembly ctx).tables[87]? = some (sourceWord ctx.source.host.io.hints) := by
  let finish := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  have base := WriteMixedFixedResources.registered_at ctx.image ctx.source ctx.target finish (.hint true)
  change (WriteSourceRegistry.base ctx.image ctx.source ctx.target finish).tables[87]? = some (sourceWord _) at base
  have spatial := spatial_component_at ctx ⟨87,by decide⟩ (by decide)
  change (NativeShard.SpatialReads.assembly ctx).tables[87]? = _ at spatial
  rw [WriteSourceRegistry.tables_eq, List.getElem?_mapIdx, base, Option.map_some] at spatial
  change (NativeShard.SpatialReads.assembly ctx).tables[87]? = some (sourceWord _) at spatial
  rw [(Payload.appended ctx).tables]
  change (((Payload.prior ctx).tables.mapIdx (Payload.decorate ctx) ++ Payload.extra ctx)[87]?) = _
  rw [List.getElem?_append_left (by rw [List.length_mapIdx,HintPeaks.table_count]; decide),
    List.getElem?_mapIdx]
  have old : (Payload.prior ctx).tables[87]? = some (sourceWord ctx.source.host.io.hints) := by
    rw [Payload.retains ctx (by decide)]
    change (((((HostResources.base ctx).tables.set 106 _) ++ _).set 63 _)[87]?) = _
    rw [List.getElem?_set_ne (by decide),List.getElem?_append_left (by rw [List.length_set,withEventCounter_count]; decide),
      List.getElem?_set_ne (by decide)]
    change ((((NativeShard.SpatialReads.assembly ctx).tables.set 6 _ ++ _)[87]?)) = _
    rw [List.getElem?_append_left (by rw [List.length_set,NativeShard.SpatialReads.table_count]; decide),
      List.getElem?_set_ne (by decide),spatial]
  rw [old,Option.map_some]
  rfl

/-- The actual private-input word publisher in the complete production verifier. -/
def hintSourceSlot (ctx : InstalledAssembly.Context) :
    TableSlot (Payload.assembly ctx).tables (sourceWord ctx.source.host.io.hints) :=
  TableSlot.ofGetElem? (source_at ctx)

variable {c : BootClaim}

/-- Project the installed source table to a fixed public port budget. Its opening
includes the public FIFO prefix and the complete external suffix, including unread hints. -/
def Witness.hintSource (w : Witness c) (nodes bytes count : Nat) : SourcePorts nodes bytes count Fp :=
  let t := (hintSourceSlot (context c w.hints w.target)).table w.rows
  (pack nodes bytes (c.publicInputs.hints ++ w.hints), padPorts count (StaticTable.payloadPorts WordRecord t))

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

/-- Extract the actual publications only when the entire FIFO and physical ledger
fit. Insufficient space for an unread node or a zero-weight row also fails. -/
def Witness.hintSource? (w : Witness c) (nodes bytes count : Nat) : Option (SourcePorts nodes bytes count Fp) := do
  let xs := c.publicInputs.hints ++ w.hints
  guard (xs.length ≤ nodes && xs.all (fun b => b.length ≤ bytes))
  guard (((hintSourceSlot (context c w.hints w.target)).table w.rows).table.length ≤ count)
  return w.hintSource nodes bytes count

/-- A successful extraction gives the exact bounded source certified by the boot witness. -/
theorem Witness.hintSource?_eq_some_iff (w : Witness c) {nodes bytes count : Nat}
    (x : SourcePorts nodes bytes count Fp) :
    w.hintSource? nodes bytes count = some x ↔ Fits nodes bytes (c.publicInputs.hints ++ w.hints) ∧
      ((hintSourceSlot (context c w.hints w.target)).table w.rows).table.length ≤ count ∧
      w.hintSource nodes bytes count = x := by
  simp only [Witness.hintSource?, guard, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Fits]
  split <;> split <;> simp_all

/-- The existing release resource limits suffice for complete extraction and native
reconstruction for every accepted boot. Smaller allocations use the exact fit test above. -/
theorem Witness.hintSource_capacity (w : Witness c) (checked : w.check = true)
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    InRange (c.publicInputs.hints ++ w.hints) ∧
      (w.hintSource? c.limits.liveHints c.limits.liveHintBytes
        (2 ^ Nat.clog 2 ((c.limits.boundaryBytes - 125) / 8))).isSome = true := by
  let xs := c.publicInputs.hints ++ w.hints
  obtain ⟨target,events,run,_⟩ := w.sound checked
  have exec := run.1.1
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
