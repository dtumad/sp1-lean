module

public import ToClean.Air.EnsembleBuild
public import ToClean.Circuit.VerifierAssertions
public import ToClean.Circuit.VerifierInteractions

/-! # Channel registration and fresh public checks

Clean requires every component and the verifier to declare their channels.
An unregistered channel therefore has no occurrences in either part of the
ledger. These consequences belong with Clean's ensemble interface. The
allocator below uses the complete registry to give a new public assertion
a distinct name.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat
open Circuit

variable {F : Type} [FiniteField F] {PublicIO : TypeMap} [ProvableType PublicIO]

/-- The verifier's literal operations use only the ensemble's registered channels. -/
theorem Ensemble.verifierOperations_channels_subset (ens : Ensemble F PublicIO) :
    ens.verifierOperations.channels ⊆ ens.channels :=
  fun {ch} member => ens.verifier_channels ((Verifier.Program.mem_channels_iff _ ch).mpr member)

private theorem no_values {ops : Operations F} {ch : RawChannel F} (absent : ch ∉ ops.channels)
    (env : Environment F) : ops.interactionValuesWith ch env = [] := by
  have empty : ops.interactionsWith ch = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro interaction member
    have different : interaction.channel ≠ ch := fun same =>
      absent (same ▸ List.mem_map_of_mem member)
    simpa using different
  simp only [Operations.interactionValuesWith, empty, List.map_nil]

/-- The verifier has no occurrences on an unregistered channel, at any environment. -/
theorem Ensemble.verifier_silent (ens : Ensemble F PublicIO) (ch : RawChannel F)
    (absent : ch ∉ ens.channels) (env : Environment F) :
    ens.verifierOperations.interactionValuesWith ch env = [] :=
  no_values (fun member => absent (ens.verifierOperations_channels_subset member)) env

/-- Channel absence applies to each registered component at any environment. -/
theorem Ensemble.component_silent (ens : Ensemble F PublicIO) (ch : RawChannel F)
    (absent : ch ∉ ens.channels) (component : Component F) (member : component ∈ ens.tables)
    (env : Environment F) : component.operations.interactionValuesWith ch env = [] := by
  apply no_values _ env
  intro used
  apply absent
  apply ens.tables_channels component member
  apply component.circuit.channels_subset component.rowInputVar component.rowOffset
  rw [Operations.channels, Component.interactions_eq] at used
  exact used

/-- The complete table contribution is empty even before the verifier ledger is included. -/
theorem EnsembleWitness.tables_silent {ens : Ensemble F PublicIO} (w : EnsembleWitness ens)
    (ch : RawChannel F) (absent : ch ∉ ens.channels) :
    w.toTables.interactionsWith ch = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro table member
  apply List.flatMap_eq_nil_iff.mpr
  intro row _
  exact ens.component_silent ch absent table.component
    (EnsembleWitness.component_mem_tables_of_mem member) _

namespace VerifierChannel

/-- The ensemble registry covers every verifier and component interaction. -/
def channelNames (ens : Ensemble F PublicIO) : List String :=
  ens.channels.map (·.name)

private theorem length_le_nameBound {names : List String} {name : String} (member : name ∈ names) :
    name.length ≤ names.foldr (fun name bound => max name.length bound) 0 := by
  induction names with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.le_max_left ..
    · exact le_trans (ih member) (Nat.le_max_right ..)

/-- Use the requested name whenever available. If it is occupied, generate a longer
name, using the same length argument as verifier channel installation. -/
def freshName (preferred : String) (names : List String) : String :=
  if preferred ∈ names then preferred ++ String.ofList
    (List.replicate (names.foldr (fun name bound => max name.length bound) 0 + 1) '_') else preferred

/-- The allocated name is fresh across the entire supplied inventory. -/
theorem freshName_not_mem (preferred : String) (names : List String) : freshName preferred names ∉ names := by
  unfold freshName
  split
  · intro member
    have upper := length_le_nameBound member
    simp only [String.length_append,String.length_ofList,List.length_replicate] at upper
    omega
  · assumption

/-- A name longer than every registered or actually used name, preserving the check's stem. -/
def channelName (stem : String) (ens : Ensemble F PublicIO) : String :=
  stem ++ String.ofList
    (List.replicate ((channelNames ens).foldr (fun name bound => max name.length bound) 0 + 1) '_')

/-- The dedicated channel enforcing zero values, fresh for the entire original ensemble. -/
def channel (stem : String) (ens : Ensemble F PublicIO) : RawChannel F :=
  (Verifier.zeroChannel (F := F) (channelName stem ens)).toRaw

/-- Fresh names either retain the preferred spelling or acquire a trailing underscore. -/
theorem ne_freshName {name preferred : String} (suffix : name.toList.getLast? ≠ some '_')
    (distinct : name ≠ preferred) (names : List String) : name ≠ freshName preferred names := by
  unfold freshName
  split
  · intro eq
    apply suffix
    rw [eq]
    simp [List.replicate_succ']
  · exact distinct

/-- Generated verifier channels always end in an underscore, independently of the registry. -/
theorem ne_channel_name {name : String} (suffix : name.toList.getLast? ≠ some '_')
    (stem : String) (ens : Ensemble F PublicIO) : name ≠ (channel stem ens).name := by
  intro same
  apply suffix
  rw [same]
  change (channelName stem ens).toList.getLast? = _
  simp [channelName, List.replicate_succ']

/-- The allocated name is absent even before comparing dependent channel predicates. -/
theorem name_not_mem (stem : String) (ens : Ensemble F PublicIO) :
    (channel stem ens).name ∉ ens.channels.map (·.name) := by
  intro member
  have bound := length_le_nameBound (names := channelNames ens)
    member
  simp only [channel, Verifier.zeroChannel, Channel.toRaw, channelName,
    String.length_append, String.length_ofList, List.length_replicate] at bound
  omega

/-- The allocated name starts with `stem`, so it differs from every name that does not, whatever
the ensemble. -/
theorem name_ne_of_not_prefix (stem : String) (ens : Ensemble F PublicIO) {name : String}
    (unprefixed : ¬ stem.toList <+: name.toList) : (channel stem ens).name ≠ name := by
  intro same
  apply unprefixed
  rw [← same]
  simp only [channel, Verifier.zeroChannel, Channel.toRaw, channelName, String.toList_append]
  exact List.prefix_append _ _

/-- The channel differs from every channel whose name does not start with `stem`. -/
theorem channel_ne_of_not_prefix (stem : String) (ens : Ensemble F PublicIO) {other : RawChannel F}
    (unprefixed : ¬ stem.toList <+: other.name.toList) : channel stem ens ≠ other :=
  fun same => name_ne_of_not_prefix stem ens unprefixed (congrArg RawChannel.name same)

/-- A new verifier channel is absent from the original complete registry. -/
theorem not_mem (stem : String) (ens : Ensemble F PublicIO) : channel stem ens ∉ ens.channels :=
  fun used => name_not_mem stem ens (List.mem_map_of_mem used)

end VerifierChannel
end Clean.Air.Flat
