module

public import SP1Clean.Soundness.SystemTables
import ToClean.Air.TableBuild
import ToClean.Air.EnsembleBuild
public import SP1Clean.Machine.Ledger.InteractionProjection

/-! # Channel use in the native ensemble

Clean records channel closure and name uniqueness in each ensemble. SP1
additionally distinguishes instruction channels, core channels and the two
buses attached to SyscallInstrs. We use these bounds to prove silence
outside the registered tables, and prove that ledger kinds distinguish the
declared channels. Filtering the ledger preserves order and multiplicities.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness

open SP1Clean
open Air.Flat
open Circuit
open SP1Clean.Channels (stateChannel byteChannel programChannel memoryChannel exitChannel
  syscallChannel publicValuesChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-- Every instruction stays on the core buses. -/
theorem sp1Tables_channels_subset : ∀ c ∈ sp1Tables (p := p),
    c.circuit.channels ⊆ sp1CoreChannels (p := p) :=
  fun _ member => List.Subset.trans (sp1Tables_instructionChannels member)
    (List.subset_append_left _ _)

/-- The public verifier operates on the core buses. -/
theorem sp1Ensemble_verifier_channels_subset_core :
    (sp1Ensemble (p := p)).verifierOperations.channels ⊆ sp1CoreChannels (p := p) :=
  fun {ch} member => sp1StateVerifierProgram_channels ((Verifier.Program.mem_channels_iff _ ch).mpr member)

/-- Every provider except SyscallInstrs stays on the core buses. -/
theorem sp1ProviderTables_channels_subset_core : ∀ c ∈ sp1ProviderTables (p := p),
    c.circuit.channels ⊆ sp1CoreChannels (p := p) ∨
      c = (SyscallInstrsChip.component (p := p)) := by
  intro component member
  obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
  by_cases system : id = .syscallInstrs
  · subst id
    exact Or.inr rfl
  exact Or.inl (providerTableFor_channels_subset_core_of_ne id system)

/-- Every physical table uses only the core buses, except `SyscallInstrs`. -/
theorem sp1Ensemble_tables_channels_subset_core :
    ∀ component ∈ (sp1Ensemble (p := p)).tables,
      component.circuit.channels ⊆ sp1CoreChannels (p := p) ∨
        component = (SyscallInstrsChip.component (p := p)) := by
  intro component hc
  rw [sp1Ensemble_tables, List.mem_append] at hc
  rcases hc with hc | hc
  · exact Or.inl (sp1Tables_channels_subset _ hc)
  · exact sp1ProviderTables_channels_subset_core _ hc

/-- The registry's distinct component names make the exception positional. -/
theorem sp1Ensemble_tables_channels_subset_core_of_ne (i : ℕ)
    (hi : i < (sp1Ensemble (p := p)).tables.length) (hne : i ≠ syscallInstrsIndex) :
    ((sp1Ensemble (p := p)).tables[i]'hi).circuit.channels ⊆ sp1CoreChannels (p := p) := by
  rcases sp1Ensemble_tables_channels_subset_core _ (List.getElem_mem hi) with core | system
  · exact core
  exact (hne (syscallInstrsTableSlot.index_eq_of_component system)).elim

/-- No physical instruction can contribute to the exit ledger. -/
theorem sp1Tables_exitChannel_not_mem : ∀ c ∈ sp1Tables (p := p),
    (exitChannel (p := p)).toRaw ∉ c.circuit.channels := by
  intro component member used
  have inside := sp1Tables_instructionChannels member used
  simp [sp1InstructionChannels, sp1DataChannels, circuit_norm] at inside

/-- Only Halt and SyscallInstrs can contribute to the provider exit ledger. -/
theorem sp1ProviderTables_exitChannel_not_mem :
    ∀ component ∈ (sp1ProviderTables (p := p)).take (stateSilentProviderTableCount + 1),
      exitChannel.toRaw ∉ component.circuit.channels := by
  have earlier : ∀ id ∈ ProviderTableId.all.take (stateSilentProviderTableCount + 1),
      id ≠ .halt ∧ id ≠ .syscallInstrs := by decide
  intro component member used
  rw [sp1ProviderTables, ← List.map_take] at member
  obtain ⟨id, inside, rfl⟩ := List.mem_map.mp member
  have ⟨halt, syscall⟩ := earlier id inside
  have bound := providerChannels_subset_instruction halt syscall (provider_channels _ used)
  simp [sp1InstructionChannels, sp1DataChannels, circuit_norm] at bound

/-- With no rows at the syscall slot, the witness is silent outside the core buses.
The general execution theorem permits active syscalls and accounts for those messages. -/
theorem witness_interactionsWith_eq_nil_of_not_core
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (hEmpty : ∀ t, witness.tables[syscallInstrsIndex]? = some t → t.table = [])
    {ch : RawChannel (ZMod p)} (hch : ch ∉ sp1CoreChannels (p := p)) :
    witness.interactionsWith ch = [] := by
  have verifierSilent : witness.verifierInteractionsWith ch = [] := by
    simp only [EnsembleWitness.verifierInteractionsWith, Operations.interactionValuesWith,
      Operations.interactionsWith, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
    intro interaction member same
    apply hch
    apply sp1Ensemble_verifier_channels_subset_core
    exact same ▸ List.mem_map_of_mem member
  rw [EnsembleWitness.interactionsWith, verifierSilent, List.nil_append,
    Tables.interactionsWith, List.flatMap_eq_nil_iff]
  intro table htable
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp htable
  have hlen : i < (sp1Ensemble (p := p)).tables.length := by rw [witness.same_length]; exact hi
  by_cases hidx : i = syscallInstrsIndex
  · subst hidx
    rw [Air.Flat.Table.interactionsWith, hEmpty _ (List.getElem?_eq_getElem hi)]
    rfl
  · refine Air.Flat.Table.interactionsWith_nil_of_channel_not_mem fun hmem => hch ?_
    have hchan := congrArg (fun c : Component (ZMod p) => c.circuit.channels)
      (witness.same_circuits i hlen)
    exact sp1Ensemble_tables_channels_subset_core_of_ne i hlen hidx (hchan ▸ hmem)

/-- SP1's syscall bus carries nothing while the syscall table has no rows. -/
theorem witness_syscallChannel_silent (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (hEmpty : ∀ t, witness.tables[syscallInstrsIndex]? = some t → t.table = []) :
    witness.interactionsWith Channels.syscallChannel.toRaw = [] :=
  witness_interactionsWith_eq_nil_of_not_core witness hEmpty (by
    simp [sp1CoreChannels_eq, Channels.syscallChannel_eq_stateChannel_false,
      Channels.syscallChannel_eq_byteChannel_false,
      Channels.syscallChannel_eq_programChannel_false,
      Channels.syscallChannel_eq_memoryChannel_false,
      Channels.syscallChannel_eq_exitChannel_false])

/-- The native public-values bus carries nothing while the syscall table has no rows. -/
theorem witness_publicValuesChannel_silent (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (hEmpty : ∀ t, witness.tables[syscallInstrsIndex]? = some t → t.table = []) :
    witness.interactionsWith Channels.publicValuesChannel.toRaw = [] :=
  witness_interactionsWith_eq_nil_of_not_core witness hEmpty (by
    simp [sp1CoreChannels_eq, Channels.publicValuesChannel_eq_stateChannel_false,
      Channels.publicValuesChannel_eq_byteChannel_false,
      Channels.publicValuesChannel_eq_programChannel_false,
      Channels.publicValuesChannel_eq_memoryChannel_false,
      Channels.publicValuesChannel_eq_exitChannel_false])

/-- The seven declared channels are distinguished by their ledger kinds. -/
theorem channel_eq_of_kindOf_eq {c₁ c₂ : RawChannel (ZMod p)}
    (h₁ : c₁ ∈ (sp1Ensemble (p := p)).channels) (h₂ : c₂ ∈ (sp1Ensemble (p := p)).channels)
    (hkind : kindOf c₁.name = kindOf c₂.name) : c₁ = c₂ := by
  have distinct : ((sp1Ensemble (p := p)).channels.map (fun ch => kindOf ch.name)).Nodup := by
    change ([.State, .Byte, .Program, .Memory, .Exit, .Syscall, .PublicValues] :
      List InteractionKind).Nodup
    decide
  exact List.inj_on_of_nodup_map distinct h₁ h₂ hkind

/-- Filtering the complete witness ledger by a registered kind keeps exactly that channel's
ordered occurrences, including verifier emissions and zero multiplicities. -/
theorem witness_channelLedger_eq_filter_kind
    (witness : Air.Flat.EnsembleWitness (sp1Ensemble (p := p)))
    (channel : RawChannel (ZMod p)) (registered : channel ∈ (sp1Ensemble (p := p)).channels)
    (kind : InteractionKind) (channelKind : kindOf channel.name = kind) :
    (witness.interactionsWith channel).map Interaction.toAccess =
      (witness.interactions.map Interaction.toAccess).filter (fun access => access.1 = kind) := by
  classical
  rw [Air.Flat.EnsembleWitness.interactionsWith_eq_filter, List.filter_map]
  apply congrArg (List.map Interaction.toAccess)
  apply List.filter_congr
  intro interaction member
  by_cases same : interaction.channel = channel
  · simp only [Function.comp_def, Interaction.toAccess, same, channelKind, decide_true]
  · have different : kindOf interaction.channel.name ≠ kind := fun selected =>
      same (channel_eq_of_kindOf_eq (EnsembleWitness.channel_mem_of_mem_interactions member)
        registered (selected.trans channelKind.symm))
    simp only [Function.comp_def, Interaction.toAccess, different, same, decide_false]

/-- **The side condition `Machine/Ledger/CleanLedger.lean`'s kind-filter asks of a table**, discharged for
every table of this ensemble: an interaction whose kind matches a declared channel's *is* on that
channel. Both halves are already proved — the table emits only on the ensemble's channels, and those
seven have seven distinct kinds. -/
theorem interactions_channel_eq_of_kindOf (table : Table (ZMod p))
    (hcomponent : table.component ∈ (sp1Ensemble (p := p)).tables)
    (channel : RawChannel (ZMod p)) (hchannel : channel ∈ (sp1Ensemble (p := p)).channels) :
    ∀ i ∈ table.interactions, kindOf i.channel.name = kindOf channel.name →
      i.channel = channel := by
  intro i hi hkind
  exact channel_eq_of_kindOf_eq
    ((sp1Ensemble (p := p)).tables_channels _ hcomponent
      (Air.Flat.Table.channel_mem_channels_of_mem_interactions table i hi))
    hchannel hkind

end SP1Clean.Soundness
