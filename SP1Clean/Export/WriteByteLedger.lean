module

public import SP1Clean.Export.WriteByteConsumers
import SP1Clean.Export.WriteByteProviderInstallation
public import SP1Clean.Export.WriteObservationBuild

/-! # Byte demand and supply on the installed native ledger

The 23 original providers form the interval starting at supervisor position 32. Splitting
that interval out of the full ledger preserves every verifier, supervisor and observation
site, including padding and multiple occurrences of the same message.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteByteLedger
open Circuit Air.Flat Semantics Soundness Channels WriteSourceRegistry ByteProviderDemand
variable {image : ProgramImage} {source target : ExecutionSnapshot} {finish : HostHintQueue.State SP1Field}
variable (w : EnsembleWitness (base image source target finish))

/-- All original physical reader tables in verifier order. -/
@[expose] def clients : List (Table SP1Field) := w.tables.take 32 ++ w.tables.drop 55

/-- The 23 actual provider slots in the supervisor. -/
@[expose] def providers : List (Table SP1Field) := (w.tables.drop 32).take 23

/-- Actual Byte pulls requested by the verifier, every original client and the native
observation extension. This list is the input to the provider tally. -/
@[expose] noncomputable def demand (suffix : List (Table SP1Field)) : List (Interaction SP1Field) :=
  w.verifierInteractionsWith byteChannel.toRaw ++ (clients w ++ suffix).flatMap (·.interactionsWith byteChannel.toRaw)

/-- All nonprovider interactions lie on the selected channel, independently of any
assumption on the prover data. -/
theorem on_byte (suffix : List (Table SP1Field)) : ∀ i ∈ demand w suffix, i.channel = byteChannel.toRaw := by
  intro i seen
  rcases List.mem_append.mp seen with seen | seen
  · obtain ⟨a,member,rfl⟩ := List.mem_map.mp seen
    exact Operations.channel_eq_of_mem_interactionsWith member
  · obtain ⟨t,_,member⟩ := List.mem_flatMap.mp seen
    exact t.channel_eq_of_mem_interactionsWith member

/-- Partition the physical provider window while preserving every verifier, reader and suffix occurrence. -/
theorem split_rows (suffix : List (Table SP1Field)) :
    (w.interactionsWith byteChannel.toRaw ++ suffix.flatMap (·.interactionsWith byteChannel.toRaw)).Perm
      (demand w suffix ++ (providers w).flatMap (·.interactionsWith byteChannel.toRaw)) := by
  have reorder {α : Type} (publicRows first supplied last observer : List α) :
      (((publicRows ++ (first ++ (supplied ++ last))) ++ observer)).Perm
        ((publicRows ++ ((first ++ last) ++ observer)) ++ supplied) := by
    simp only [List.append_assoc]
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁ := supplied) (l₂ := last ++ observer)).append_left first).append_left publicRows
  change ((w.verifierInteractionsWith byteChannel.toRaw ++ w.tables.flatMap (·.interactionsWith byteChannel.toRaw)) ++ _).Perm _
  conv_lhs => rw [← List.take_append_drop 32 w.tables, ← List.drop_take_append_drop w.tables 32 23]
  simp only [demand,clients,providers,List.flatMap_append]
  exact reorder ..

/-- Restoring the literal provider window recovers the complete installed Byte ledger
up to permutation, including all registered suffix tables. -/
theorem split (suffix : List (Table SP1Field)) (registered : suffix.map Table.component = WriteObservationAssembly.tables source target) :
    ((WriteObservationAssembly.build w suffix registered).interactionsWith byteChannel.toRaw).Perm
      (demand w suffix ++ (providers w).flatMap (·.interactionsWith byteChannel.toRaw)) := by
  rw [WriteObservationAssembly.build_ledger,installSources_ledger _ _ (by
    intro eq; exact Bool.noConfusion (congrArg (fun c => c.name == "SP1Byte") eq))]
  exact split_rows w suffix

/-- The exact unweighted cost of the reader ledger counts disabled physical rows and
the complete public verifier as well as the observation suffix. -/
theorem demand_length (suffix : List (Table SP1Field)) :
    (demand w suffix).length = ((base image source target finish).verifierOperations.interactionsWith byteChannel.toRaw).length +
      ((clients w ++ suffix).map fun t => t.length * t.component.channelWidth byteChannel.toRaw).sum := by
  simp only [demand,EnsembleWitness.verifierInteractionsWith,Operations.interactionValuesWith,
    List.length_append,List.length_flatMap,List.length_map,Table.interactionsWith_length]

/-- A generated provider window closes the complete native Byte ledger against the
physical read tally and gives its exact occurrence count. -/
theorem funded (suffix : List (Table SP1Field)) (registered : suffix.map Table.component = WriteObservationAssembly.tables source target)
    (reads : WriteByteConsumers.Reads (demand w suffix)) (data : ProverData SP1Field)
    (installed : (providers w).flatMap (·.interactionsWith byteChannel.toRaw) =
      supply (requested (demand w suffix)) (readerCount (demand w suffix))
        (requested_servable _ (fun i member => (reads i member).2)) data) :
    let actual := (WriteObservationAssembly.build w suffix registered).interactionsWith byteChannel.toRaw
    LogUpBalanced actual ∧ actual.length = (demand w suffix).length +
      (all.map fun id => WitnessGeneration.demandHeight (keys (requested (demand w suffix)) id).length).sum := by
  have same := split w suffix registered
  rw [installed] at same
  have paid := funded_readers data (demand w suffix) (on_byte w suffix)
    (fun i seen => (reads i seen).1) (fun i seen => (reads i seen).2)
  exact ⟨fun msg => (balanceOf_perm same).trans (paid.1 msg),same.length_eq.trans paid.2⟩

end SP1Clean.Export.WriteByteLedger
