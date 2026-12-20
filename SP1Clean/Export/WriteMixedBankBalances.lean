module

public import SP1Clean.Export.CheckedLedger
public import SP1Clean.Proofs.Completeness.MixedCommitDeclarations
import SP1Clean.Export.WriteObservationHandoff
public import SP1Clean.Export.WriteMixedHostData
import SP1Clean.Soundness.HostHintReadBanks
import SP1Clean.Soundness.HostObservedProducers
import ToClean.Air.TableEvaluation

/-! # The complete WRITE observer balances both mutable commitment-bank channels

The original host registry identifies the only nine physical participants in each bank's state
channel. Neither receipt installation nor the appended observation components alter those signed
occurrences, and the original mixed execution supplies both endpoint banks.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteMixedHostTables

open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard
open WriteSourceRegistry

variable {image : ProgramImage} {source target : ExecutionSnapshot} {finish : HostHintQueue.State SP1Field}

private abbrev boundary (w : EnsembleWitness (base image source target finish)) :=
  HostFinalMemory.baseWitness (HostObserved.baseWitness w)

private theorem bank_silent (d : Bool) (suffix : List (Table SP1Field))
    (physical : suffix.map Table.component = WriteObservationAssembly.tables source target) :
    suffix.flatMap (·.interactionsWith (HostCommitChip.stateChannel d).toRaw) = [] := by
  have absent : (HostCommitChip.stateChannel (p := SP1Prime) d).name ∉
      (WriteObservationAssembly.tables source target).flatMap (fun c => c.circuit.channels.map RawChannel.name) := by
    cases d <;> exact of_decide_eq_true rfl
  apply List.flatMap_eq_nil_iff.mpr
  intro t used
  apply Table.interactionsWith_nil_of_channel_not_mem
  exact fun member => absent (List.mem_flatMap.mpr ⟨t.component, physical ▸ List.mem_map_of_mem used, List.mem_map_of_mem member⟩)

variable {events : List ExecutionEvent} (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (header : SP1PublicIO SP1Field) (remaining : Remaining image source target finish)
    (packets : List WriteObservations.Packet)

/-- The physical bank is precisely the two verifier endpoints and nine generated tables,
including disabled occurrences and their original multiplicities. -/
theorem installed_bank_ledger (suffix : List (Table SP1Field)) (physical : suffix.map Table.component = WriteObservationAssembly.tables source target)
    (d : Bool) :
    let w := WriteMixedSourceTables.ofExecution run routed finish data hint header (install run.1 data remaining) packets
    let full := WriteObservationAssembly.build w suffix physical
    let ch := HostCommitChip.stateChannel (p := SP1Prime) d
    (full.interactionsWith ch.toRaw).Perm
      ([ch.pushedValue (HostCommitBoundary.start (HostCommitEnsemble.sourceValues d source.host)),
        ch.pulledValue (HostCommitBoundary.final (HostCommitEnsemble.sourceValues d target.host))] ++
        HostCommitBank.indices.flatMap (fun idx => (table run.1 data (.bank d idx)).interactionsWith ch.toRaw)) := by
  intro w full
  let ch := (HostCommitChip.stateChannel (p := SP1Prime) d).toRaw
  dsimp only
  change ((WriteObservationAssembly.build w suffix physical).interactionsWith ch).Perm _
  have baseLedger : (boundary w).interactionsWith ch = w.interactionsWith ch := WriteObservationAssembly.bank_boundary_ledger w d
  rw [WriteObservationAssembly.build_ledger,
    show suffix.flatMap (·.interactionsWith ch) = [] from bank_silent d suffix physical, List.append_nil,
    installSources_ledger w _ (by apply ne_of_apply_ne RawChannel.name; cases d <;> decide), ← baseLedger]
  have ledger := HostHintReadBanks.interactions (extra := FinalMemoryChecks.checkTables target.sail.memorySnapshot)
    (sourceNames := HostFinalMemory.source_unique_names image source target.sail.memorySnapshot) d (boundary w)
  have arrays := (HostFinalMemory.baseWitness_rows (HostObserved.baseWitness w)).trans (HostObserved.baseWitness_rows w)
  have built (idx : HostCommitBank.Index) :
      let slot := HostTableRegistry.installedBankSlot image source finish target.host (FinalMemoryChecks.checkTables target.sail.memorySnapshot)
        (HostFinalMemory.sourceChannels target.sail.memorySnapshot)
        (sourceNames := HostFinalMemory.source_unique_names image source target.sail.memorySnapshot) d idx
      (slot.table (boundary w)).interactionsWith ch = (table run.1 data (.bank d idx)).interactionsWith ch := by
    intro slot
    have whereAt : slot.index.val = position (.bank d idx) :=
      HostTableRegistry.installedBankSlot_index image source finish target.host _ _
        (sourceNames := HostFinalMemory.source_unique_names image source target.sail.memorySnapshot) d idx
    have before := original_arrays run routed data hint header remaining packets (.bank d idx)
    change (w.tables.map Table.table)[position (.bank d idx)]? = _ at before
    have actual := congrArg (fun xs : List (List (Array SP1Field)) => xs[slot.index.val]?) arrays
    change ((boundary w).tables.map Table.table)[slot.index.val]? = (w.tables.map Table.table)[slot.index.val]? at actual
    rw [whereAt, before, ← whereAt, List.getElem?_map, List.getElem?_eq_getElem (by rw [← (boundary w).same_length]; exact slot.index.isLt)] at actual
    apply Table.interactionsWith_eq_of_rows (slot.table (boundary w)) (table run.1 data (.bank d idx)) ch (Option.some.inj actual)
    exact congrArg (fun c : Component SP1Field => c.operations.interactionsWith ch)
      ((slot.table_component (boundary w)).trans (registered run.1 data (.bank d idx)).symm)
  have family : (HostHintReadBanks.bankTables d (boundary w)).flatMap (·.interactionsWith ch) =
      HostCommitBank.indices.flatMap (fun idx => (table run.1 data (.bank d idx)).interactionsWith ch) := by
    rw [HostHintReadBanks.bankTables, List.flatMap_map]
    exact List.flatMap_congr fun idx _ => built idx
  rw [show (HostHintReadBanks.bankTables d (boundary w)).flatMap (·.interactionsWith (HostCommitChip.stateChannel d).toRaw) = _ from family] at ledger
  exact ledger

/-- Two public endpoints and two terminal entries surround the two occurrences per
physical row in each of the eight commitment lanes. -/
@[expose] def bankStateSites {limits : ResourceLimits} (execution : AdmissibleExecution limits SP1Prime image source target events)
    (d : Bool) : Nat := 4 + 2 * CommitBanks.declarationSites (bankRows execution d)

/-- The generated bank ledger fits and matches on the complete original observer. -/
theorem installed_bank_checked (suffix : List (Table SP1Field)) (physical : suffix.map Table.component = WriteObservationAssembly.tables source target)
    (d : Bool) :
    let w := WriteMixedSourceTables.ofExecution run routed finish data hint header (install run.1 data remaining) packets
    let full := WriteObservationAssembly.build w suffix physical
    CheckedLedger (full.interactionsWith (HostCommitChip.stateChannel d).toRaw) (bankStateSites run.1 d) := by
  intro w full
  let ch := HostCommitChip.stateChannel (p := SP1Prime) d
  let rs := bankRows run.1 d
  let ts := fun idx => (table run.1 data (.bank d idx)).interactionsWith ch.toRaw
  have each (i : HostCommitBank.Index) : (ts i).length = match i with
      | none => 2
      | some slot => 2 * WitnessGeneration.demandHeight (CommitBanks.lane slot rs).length :=
    WriteMixedHostTables.bank_state_count run.1 data d i
  have total : (HostCommitBank.indices.flatMap ts).length = 2 * CommitBanks.declarationSites rs + 2 := by
    simp only [HostCommitBank.indices,List.flatMap_append,List.length_append,List.flatMap_map,List.length_flatMap,
      each,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      CommitBanks.declarationSites,List.sum_map_mul_left]
  have perm := installed_bank_ledger run routed data hint header remaining packets suffix physical d
  apply CheckedLedger.of_perm _ perm
  apply CheckedLedger.of_size_lt
  · rw [List.length_append]
    change 2 + (HostCommitBank.indices.flatMap ts).length = _
    rw [total]
    change 2 + (2 * CommitBanks.declarationSites rs + 2) = 4 + 2 * CommitBanks.declarationSites rs
    omega
  · have limit := CommitBanks.declarationSites_le_twice rs
    have count : rs.length ≤ 2^21 := by
      rw [(CommitBanks.rows_origins (bankRows_eq run.1 d)).length_eq]
      exact (List.length_filterMap_le ..).trans run.1.work.1
    change 4 + 2 * CommitBanks.declarationSites rs < SP1Prime
    apply lt_trans ?_ pow25_lt_sp1Prime
    omega
  · exact bank_state_balanced run.1 data d

end SP1Clean.Export.WriteMixedHostTables
