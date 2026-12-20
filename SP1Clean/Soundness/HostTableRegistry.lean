module

public import SP1Clean.Soundness.HostHintQueueBoundary
public import ToClean.Air.TableSlot

/-! # Registered positions of native host component blocks

The source-backed registration has one ordered component list. Bank references name their
actual receiver or terminal component and remain valid when resource blocks are appended.
The installed reference accounts for the protected CPU prefix and its HALT replacement once;
consumers read original tables through `TableSlot`, without maintaining their own offsets.
-/

public section

open Clean

namespace SP1Clean.Soundness.HostTableRegistry

open Circuit Air.Flat Semantics HostHintReadLocal HostHintReadHandoff HostCommitBank

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

/-- Existing receivers and source resources followed by the registered extension block. -/
@[expose] def auxiliary (hints : List Bytes) (extra : List (Component (ZMod p))) : List (Component (ZMod p)) :=
  (receiver :: HostCallReceivers.available).map (·.component) ++
    (wordResources ++ (sourceResources hints ++ extra))

/-- The HINT_READ receiver precedes the ordinary handlers and both commitment banks. -/
theorem receivers_length :
    (receiver (p := p) :: HostCallReceivers.available).length = 21 := by
  simp [HostCallReceivers.available, HostCallReceivers.availableFor]

/-- Length of the complete host block, including all appended resources. -/
theorem auxiliary_length (hints : List Bytes) (extra : List (Component (ZMod p))) :
    (auxiliary (p := p) hints extra).length = 31 + extra.length := by
  simp only [auxiliary, List.length_append, List.length_map, receivers_length]
  change 21 + (2 + (8 + extra.length)) = _
  omega

/-- Start of each consecutive eight-handler bank in the receiver inventory. -/
@[expose] def bankStart (deferred : Bool) : ℕ := if deferred then 11 else 3

/-- Physical bank position inside the host block, including its administrative terminal. -/
@[expose] def bankPosition (deferred : Bool) : Index → ℕ
  | some slot => bankStart deferred + slot.val
  | none => if deferred then 26 else 25

/-- Every bank position lies in the registered source-backed block. -/
theorem bankPosition_lt (deferred : Bool) (index : Index) : bankPosition deferred index < 27 := by
  cases index with
  | none => cases deferred <;> decide
  | some slot => have := slot.isLt; cases deferred <;> simp only [bankPosition, bankStart, Bool.false_eq_true,
      ite_false, ite_true] <;> omega

/-- Typed receiver and terminal references, independent of the enclosing CPU prefix. -/
@[expose] def bankSlot (hints : List Bytes) (extra : List (Component (ZMod p))) (deferred : Bool) (index : Index) :
    TableSlot (auxiliary (p := p) hints extra) (view deferred index).component where
  index := ⟨bankPosition deferred index, by
    rw [auxiliary_length]
    have bound := bankPosition_lt deferred index
    omega⟩
  component_eq := by
    cases index with
    | none => cases deferred <;> rfl
    | some slot => cases deferred <;> fin_cases slot <;> rfl

variable (image : ProgramImage) (source : ExecutionSnapshot)
  (final : HostHintQueue.State (ZMod p)) (bankFinal : HostState)
  (extra : List (Component (ZMod p))) (channels : List (RawChannel (ZMod p)))
  [sourceRegistration : HostFinalMemory.Registration image source extra HostCallReceivers.available
    (HostHintReadLocal.sourceResources source.host.io.hints) channels]
  {sourceNames : HostFinalMemory.UniqueNames image source extra HostCallReceivers.available
    (HostHintReadLocal.sourceResources source.host.io.hints)}

/-- Transport any registered host slot through installation of the CPU prefix
and replacement of the earlier HALT component. -/
@[expose] def install {component : Component (ZMod p)}
    (slot : TableSlot (auxiliary source.host.io.hints extra) component) :
    TableSlot (HostHintQueueBoundary.ensemble image source final bankFinal HostCallReceivers.available
      (sourceResources source.host.io.hints ++ extra) channels sourceNames sourceRegistration.unique
      sourceRegistration.tables sourceRegistration.boundary).tables component :=
  let prefixTables := (ProtectedLocalCore.tables (p := p) image source).set
    (HostLocalCore.syscallSlot (p := p) image source).index.val HostCallLedger.producer
  let halt := HostHintQueueBoundary.haltSlot (p := p) image source []
  (slot.appendRight prefixTables).setOther halt.index.val HaltPaddingChip.component (by
    have early : halt.index.val < prefixTables.length := by
      exact halt.index.isLt.trans_eq (by
        simp only [HostLocalCore.tables, prefixTables, List.length_append,
          List.length_nil, Nat.add_zero, List.length_set])
    exact (early.trans_le (Nat.le_add_right _ slot.index.val)).ne)

/-- Installation adds just the length of the protected CPU prefix. -/
theorem install_index {component : Component (ZMod p)}
    (slot : TableSlot (auxiliary source.host.io.hints extra) component) :
    (install image source final bankFinal extra channels (sourceNames := sourceNames) slot).index.val =
      (ProtectedLocalCore.tables (p := p) image source).length + slot.index.val := by
  simp only [install, TableSlot.setOther, TableSlot.appendRight, List.length_set]

/-- Reading a registered host slot after verifier projection returns the exact
installed table, including its prover data and every row. -/
theorem install_lookup {component : Component (ZMod p)}
    (slot : TableSlot (auxiliary source.host.io.hints extra) component)
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames) :
    (HostLocalCore.auxiliaryTables (HostHintQueueBoundary.projected witness))[slot.index.val]? =
      some ((install image source final bankFinal extra channels (sourceNames := sourceNames) slot).table witness) := by
  rw [HostHintQueueBoundary.projected_auxiliaryTables, List.getElem?_drop]
  have found := (install image source final bankFinal extra channels
    (sourceNames := sourceNames) slot).table_lookup witness
  rw [install_index] at found
  exact found

/-- Typed bank registration in the actual boundary-installed local ensemble. -/
@[expose] def installedBankSlot (deferred : Bool) (index : Index) :
    TableSlot (HostHintQueueBoundary.ensemble image source final bankFinal HostCallReceivers.available
      (sourceResources source.host.io.hints ++ extra) channels sourceNames sourceRegistration.unique
      sourceRegistration.tables sourceRegistration.boundary).tables (view deferred index).component :=
  install image source final bankFinal extra channels (sourceNames := sourceNames)
    (bankSlot source.host.io.hints extra deferred index)

/-- The installed position is the original host-block position plus its CPU prefix. -/
theorem installedBankSlot_index (deferred : Bool) (index : Index) :
    (installedBankSlot image source final bankFinal extra channels (sourceNames := sourceNames) deferred index).index.val =
      63 + bankPosition deferred index := by
  rw [installedBankSlot, install_index, ProtectedLocalCore.tables_length]
  rfl

end SP1Clean.Soundness.HostTableRegistry
