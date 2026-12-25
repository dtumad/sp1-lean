module

import SP1Clean.Export.WriteOriginalInstallation
public import SP1Clean.Export.WriteHostSourceGrounding
import SP1Clean.Proofs.Completeness.MixedSyscallRouting
import ToClean.Air.TableEvaluation

/-! # Physical scope of the release ECALL channels

The ECALL slot carries every generic routing and PublicValues occurrence before
the host auxiliary tables. The generic routing ledger ends at that slot.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.MixedSyscallLedger
open Circuit Air.Flat Channels Machine Semantics Soundness TraceGen FormalModel.Shard WriteSourceRegistry

/-- The release ECALL buses shared by its native row and the host supervisor. -/
inductive Protocol where
  | routing | publicValues

/-- The original raw channel used by the release instruction. -/
@[expose] def Protocol.channel : Protocol → RawChannel SP1Field
  | .routing => (syscallChannel (p := SP1Prime)).toRaw
  | .publicValues => (publicValuesChannel (p := SP1Prime)).toRaw

variable (k : Protocol)

private noncomputable def mentions (c : Component SP1Field) : Bool :=
  (c.circuit.channels.map RawChannel.arity).contains k.channel.arity &&
    (c.circuit.channels.map RawChannel.name).contains k.channel.name

private theorem absent {c : Component SP1Field} (off : mentions k c = false) : k.channel ∉ c.circuit.channels := by
  intro used
  have seen : mentions k c = true := Bool.and_eq_true_iff.mpr
    ⟨List.contains_iff_mem.mpr (List.mem_map_of_mem used),List.contains_iff_mem.mpr (List.mem_map_of_mem used)⟩
  simp [off] at seen

private theorem off_range {cs : List (Component SP1Field)} {start count n : ℕ}
    (checked : ((cs.drop start).take count).map (mentions k) = List.replicate count false)
    (lo : start ≤ n) (hi : n < start + count) (inside : n < cs.length) : k.channel ∉ cs[n].circuit.channels := by
  have h := List.getElem_of_eq checked (i := n-start) (by simp; omega)
  simp only [List.getElem_map,List.getElem_take,List.getElem_drop,List.getElem_replicate] at h
  exact absent k (by simpa only [Nat.add_sub_of_le lo] using h)

private abbrev physical (im : ProgramImage) (s : ExecutionSnapshot) := ProtectedLocalCore.tables (p := SP1Prime) im s

private theorem initial_register_scope (s : ExecutionSnapshot) :
    k.channel ∉ (SnapshotMemoryEnsemble.viewFor (p := SP1Prime) s.sail.memorySnapshot .registers).component.circuit.channels := by
  intro used
  have seen := List.mem_map_of_mem (f := RawChannel.name) used
  change k.channel.name ∈ (s.sail.memorySnapshot.registerTable (p := SP1Prime)).name :: _ at seen
  rw [MemorySnapshot.registerTable] at seen
  revert seen
  cases k <;> exact of_decide_eq_true rfl

private theorem rom_scope (im : ProgramImage) : k.channel ∉ (FixedProgramProvider.Preprocessed.circuit (p := SP1Prime) im).channels := by
  rw [FixedProgramProvider.Preprocessed.circuit_channels]
  rw [List.mem_singleton]
  exact ne_of_apply_ne RawChannel.name (by cases k <;> decide)

private theorem boundary_scope (im : ProgramImage) (s : ExecutionSnapshot) (i : Fin 7) :
    k.channel ∉ ((physical im s)[i.val]'(by rw [ProtectedLocalCore.tables_length]; omega)).circuit.channels := by
  rcases i with ⟨n,hi⟩
  by_cases first : n = 0
  · subst n
    exact initial_register_scope k s
  by_cases memory : n < 6
  · exact off_range k (cs := physical im s) (start := 1) (count := 5) (by cases k <;> rfl) (by omega) memory (by rw [ProtectedLocalCore.tables_length]; omega)
  have atRom : n = 6 := by omega
  subst n
  exact rom_scope k im

private theorem protected_scope (im : ProgramImage) (s : ExecutionSnapshot) {n : Nat}
    (inside : n < (physical im s).length) (off : n ≠ 58) : k.channel ∉ (physical im s)[n].circuit.channels := by
  have bound := ProtectedLocalCore.tables_length (p := SP1Prime) im s
  change (physical im s).length = 63 at bound
  by_cases first : n < 7
  · exact boundary_scope k im s ⟨n,first⟩
  by_cases ordinary : n < 32
  · exact off_range k (start := 7) (count := 25) (cs := physical im s) (by cases k <;> rfl) (by omega) ordinary inside
  by_cases providers : n < 58
  · exact off_range k (start := 32) (count := 26) (cs := physical im s) (by cases k <;> rfl) (by omega) providers inside
  exact off_range k (start := 59) (count := 4) (cs := physical im s) (by cases k <;> rfl) (by omega) (by omega) inside

private theorem host_scope {image : ProgramImage} {source : ExecutionSnapshot} {aux : List (Component SP1Field)}
    (j : Fin (HostLocalCore.tables image source aux).length) (early : j.val < 63) (off : j.val ≠ 58) :
    k.channel ∉ (HostLocalCore.tables image source aux)[j].circuit.channels := by
  rcases j with ⟨n,inside⟩
  change n ≠ 58 at off
  change n < ((physical image source).set 58 HostCallLedger.producer ++ aux).length at inside
  change k.channel ∉ (((physical image source).set 58 HostCallLedger.producer ++ aux)[n]'inside).circuit.channels
  have within : n < (physical image source).length := by rw [ProtectedLocalCore.tables_length]; exact early
  rw [List.getElem_append_left (by simpa only [List.length_set] using within),List.getElem_set_ne (Ne.symm off)]
  exact protected_scope k image source within off

variable {image : ProgramImage} {source target : ExecutionSnapshot} {finish : HostHintQueue.State SP1Field}
private theorem verifier (w : EnsembleWitness (base image source target finish)) :
    (hostWitness w).verifierInteractionsWith k.channel = [] := by
  change ((_ : PublicVerifier _ _).install _).verifierOperations.interactionValuesWith k.channel _ = []
  rw [PublicVerifier.install_verifier_interactions_of_mem]
  · change (LocalCore.boundaryVerifier (p := SP1Prime)).circuitOperations.interactionValuesWith k.channel _ = []
    rw [Operations.interactionValuesWith,List.map_eq_nil_iff]
    apply List.filter_eq_nil_iff.mpr
    intro a used eq
    have channels := List.mem_map_of_mem (f := AbstractInteraction.channel) used
    have no : k.channel.name ∉ (LocalCore.boundaryVerifier (p := SP1Prime)).circuitOperations.channels.map RawChannel.name := by cases k <;> decide
    simp only [decide_eq_true_eq] at eq
    exact no (List.mem_map_of_mem (eq ▸ channels))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (by cases k <;> simp [Protocol.channel,LocalCore.baseEnsemble,sp1Ensemble_channels]))))

private theorem local_ledger {aux : List (Component SP1Field)} {channels names channelNames registered}
    (hw : EnsembleWitness (HostLocalCore.ensemble image source aux channels names channelNames registered))
    (silent : hw.verifierInteractionsWith k.channel = []) :
    hw.interactionsWith k.channel = (HostLocalCore.hostCallTable hw).interactionsWith k.channel ++
      (HostLocalCore.auxiliaryTables hw).flatMap (·.interactionsWith k.channel) := by
  let ens := HostLocalCore.ensemble image source aux channels names channelNames registered
  let slot : TableSlot ens.tables (HostCallLedger.producer (p := SP1Prime)) :=
    TableSlot.ofGetElem? (i := 58) (by rfl)
  exact slot.prefix_ledger hw k.channel 63 (by change 58 < 63; decide) silent (host_scope k)

/-- Before the host auxiliary tables the original ECALL slot contributes every
release routing and public-values occurrence, including those with zero weight. -/
theorem supervisor_prefix (w : EnsembleWitness (base image source target finish)) :
    w.interactionsWith k.channel = (raw w (.host .ecall)).interactionsWith k.channel ++
      (HostLocalCore.auxiliaryTables (hostWitness w)).flatMap (·.interactionsWith k.channel) := by
  let hw := hostWitness w
  have core := host_core_ledger w k.channel (by cases k <;> simp [Protocol.channel,LocalCore.baseEnsemble,sp1Ensemble_channels])
  have ecall : (HostLocalCore.hostCallTable hw).interactionsWith k.channel = (raw w (.host .ecall)).interactionsWith k.channel := by
    apply Table.interactionsWith_eq_of_rows
    · exact ecall_rows w
    · rw [HostLocalCore.hostCallTable_component,raw_registered]
      rfl
  exact core.symm.trans ((local_ledger k hw (verifier k w)).trans
    (congrArg (fun xs => xs ++ (HostLocalCore.auxiliaryTables hw).flatMap (·.interactionsWith k.channel)) ecall))

/-- On every physical supervisor witness the ECALL table is the sole source of
generic syscall occurrences, irrespective of its row count or weights. -/
theorem supervisor (w : EnsembleWitness (base image source target finish)) :
    w.interactionsWith Protocol.routing.channel = (raw w (.host .ecall)).interactionsWith Protocol.routing.channel := by
  have quiet : (HostLocalCore.auxiliaryTables (hostWitness w)).flatMap (·.interactionsWith Protocol.routing.channel) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro t used
    apply t.interactionsWith_nil_of_channel_not_mem
    apply absent .routing
    have profile : ((HostLocalCore.auxiliaryTables (hostWitness w)).map Table.component).map (mentions .routing) = List.replicate 35 false := by
      rw [HostLocalCore.auxiliaryTables_components]
      rfl
    exact List.eq_of_mem_replicate (profile ▸ List.mem_map_of_mem (List.mem_map_of_mem used))
  rw [supervisor_prefix,quiet,List.append_nil]

end SP1Clean.Export.MixedSyscallLedger
