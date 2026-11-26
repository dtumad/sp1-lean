import SP1Clean.Export.WriteOriginalInstallation
import SP1Clean.Export.WriteHostSourceGrounding
import SP1Clean.Proofs.Completeness.MixedSyscallRouting

/-! # Physical scope of the generic syscall router

Only the wrapped ECALL instruction emits the release's generic syscall routing
message. The native host handoff and its auxiliary tables use separate channels.
-/

namespace SP1Clean.Export.MixedSyscallLedger
open Circuit Air.Flat Channels Machine Semantics Soundness TraceGen FormalModel.Shard WriteSourceRegistry

private abbrev F := ZMod SP1Prime
private abbrev bus := (syscallChannel (p := SP1Prime)).toRaw
private def mentions (c : Component F) : Bool :=
  (c.circuit.channels.map RawChannel.arity).contains bus.arity &&
    (c.circuit.channels.map RawChannel.name).contains bus.name

private theorem absent {c : Component F} (off : mentions c = false) : bus ∉ c.circuit.channels := by
  intro used
  have seen : mentions c = true := Bool.and_eq_true_iff.mpr
    ⟨List.contains_iff_mem.mpr (List.mem_map_of_mem used),List.contains_iff_mem.mpr (List.mem_map_of_mem used)⟩
  simp [off] at seen

private theorem off_range {cs : List (Component F)} {start count n : ℕ}
    (checked : ((cs.drop start).take count).map mentions = List.replicate count false)
    (lo : start ≤ n) (hi : n < start + count) (inside : n < cs.length) : bus ∉ cs[n].circuit.channels := by
  have h := List.getElem_of_eq checked (i := n-start) (by simp; omega)
  simp only [List.getElem_map,List.getElem_take,List.getElem_drop,List.getElem_replicate] at h
  exact absent (by simpa only [Nat.add_sub_of_le lo] using h)

private abbrev physical (im : ProgramImage) (s : ExecutionSnapshot) := ProtectedLocalCore.tables (p := SP1Prime) im s

private theorem initial_register_scope (s : ExecutionSnapshot) :
    bus ∉ (SnapshotMemoryEnsemble.viewFor (p := SP1Prime) s.sail.memorySnapshot .registers).component.circuit.channels := by
  intro used
  have seen := List.mem_map_of_mem (f := RawChannel.name) used
  change bus.name ∈ (s.sail.memorySnapshot.registerTable (p := SP1Prime)).name :: _ at seen
  rw [MemorySnapshot.registerTable] at seen
  exact (of_decide_eq_true rfl : bus.name ∉ _) seen

private theorem rom_scope (im : ProgramImage) : bus ∉ (FixedProgramProvider.Preprocessed.circuit (p := SP1Prime) im).channels := by
  rw [FixedProgramProvider.Preprocessed.circuit_channels]
  rw [List.mem_singleton]
  exact ne_of_apply_ne RawChannel.name (by decide)

private theorem boundary_scope (im : ProgramImage) (s : ExecutionSnapshot) (i : Fin 7) :
    bus ∉ ((physical im s)[i.val]'(by rw [ProtectedLocalCore.tables_length]; omega)).circuit.channels := by
  rcases i with ⟨n,hi⟩
  by_cases first : n = 0
  · subst n
    exact initial_register_scope s
  by_cases memory : n < 6
  · exact off_range (cs := physical im s) (start := 1) (count := 5) rfl (by omega) memory (by rw [ProtectedLocalCore.tables_length]; omega)
  have atRom : n = 6 := by omega
  subst n
  exact rom_scope im

private theorem protected_scope (im : ProgramImage) (s : ExecutionSnapshot) {n : Nat}
    (inside : n < (physical im s).length) (off : n ≠ 58) : bus ∉ (physical im s)[n].circuit.channels := by
  have bound := ProtectedLocalCore.tables_length (p := SP1Prime) im s
  change (physical im s).length = 63 at bound
  by_cases first : n < 7
  · exact boundary_scope im s ⟨n,first⟩
  by_cases ordinary : n < 32
  · exact off_range (start := 7) (count := 25) (cs := physical im s) rfl (by omega) ordinary inside
  by_cases providers : n < 58
  · exact off_range (start := 32) (count := 26) (cs := physical im s) rfl (by omega) providers inside
  exact off_range (start := 59) (count := 4) (cs := physical im s) rfl (by omega) (by omega) inside

private theorem host_scope {image : ProgramImage} {source : ExecutionSnapshot} {aux : List (Component F)}
    (quiet : ∀ c ∈ aux, bus ∉ c.circuit.channels)
    (j : Fin (HostLocalCore.tables image source aux).length) (off : j.val ≠ 58) :
    bus ∉ (HostLocalCore.tables image source aux)[j].circuit.channels := by
  rcases j with ⟨n,inside⟩
  change n ≠ 58 at off
  change n < ((physical image source).set 58 HostCallLedger.producer ++ aux).length at inside
  change bus ∉ (((physical image source).set 58 HostCallLedger.producer ++ aux)[n]'inside).circuit.channels
  by_cases early : n < (physical image source).length
  · rw [List.getElem_append_left (by simpa only [List.length_set] using early),List.getElem_set_ne (Ne.symm off)]
    exact protected_scope image source early off
  · rw [List.getElem_append_right (by simpa only [List.length_set] using Nat.le_of_not_gt early)]
    exact quiet _ (List.getElem_mem _)

variable {image : ProgramImage} {source target : ExecutionSnapshot} {finish : HostHintQueue.State F}
private theorem verifier (w : EnsembleWitness (base image source target finish)) :
    (hostWitness w).verifierInteractionsWith bus = [] := by
  change ((_ : PublicVerifier _ _).install _).verifierOperations.interactionValuesWith bus _ = []
  rw [PublicVerifier.install_verifier_interactions_of_mem]
  · change (LocalCore.boundaryVerifier (p := SP1Prime)).circuitOperations.interactionValuesWith bus _ = []
    rw [Operations.interactionValuesWith,List.map_eq_nil_iff]
    apply List.filter_eq_nil_iff.mpr
    intro a used eq
    have channels := List.mem_map_of_mem (f := AbstractInteraction.channel) used
    have no : bus.name ∉ (LocalCore.boundaryVerifier (p := SP1Prime)).circuitOperations.channels.map RawChannel.name := by decide
    simp only [decide_eq_true_eq] at eq
    exact no (List.mem_map_of_mem (eq ▸ channels))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [LocalCore.baseEnsemble,sp1Ensemble_channels]))))

private theorem local_ledger {aux : List (Component F)} {channels names channelNames registered}
    (hw : EnsembleWitness (HostLocalCore.ensemble image source aux channels names channelNames registered))
    (quiet : ∀ c ∈ aux, bus ∉ c.circuit.channels) (silent : hw.verifierInteractionsWith bus = []) :
    hw.interactionsWith bus = (HostLocalCore.hostCallTable hw).interactionsWith bus := by
  let ens := HostLocalCore.ensemble image source aux channels names channelNames registered
  let slot : TableSlot ens.tables (HostCallLedger.producer (p := SP1Prime)) :=
    TableSlot.ofGetElem? (i := 58) (by rfl)
  exact slot.sole_ledger hw bus silent (fun j off => host_scope quiet j off)

/-- On every physical supervisor witness the ECALL table is the sole source of
generic syscall occurrences, irrespective of its row count or weights. -/
theorem supervisor (w : EnsembleWitness (base image source target finish)) :
    w.interactionsWith bus = (raw w (.host .ecall)).interactionsWith bus := by
  let hw := hostWitness w
  have onlyTable := local_ledger hw (by
    intro c member
    apply absent
    have profile : ((HostLocalCore.auxiliaryTables hw).map Table.component).map mentions = List.replicate 35 false := by
      rw [HostLocalCore.auxiliaryTables_components]
      rfl
    rw [HostLocalCore.auxiliaryTables_components] at profile
    exact List.eq_of_mem_replicate (profile ▸ List.mem_map_of_mem member)) (verifier w)
  have core := host_core_ledger w bus (by simp [LocalCore.baseEnsemble,sp1Ensemble_channels])
  refine core.symm.trans (onlyTable.trans ?_)
  apply Table.interactionsWith_eq_of_rows
  · exact ecall_rows w
  · rw [HostLocalCore.hostCallTable_component,raw_registered]
    rfl

end SP1Clean.Export.MixedSyscallLedger
