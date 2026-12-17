module

public import ToClean.Air.StaticReadCounts
public import SP1ToMathlib.ListMapMOption

/-! # Executable fixed-table counts from typed payloads and physical client ledgers

Clean's fixed table builders consume assignments to preallocated rows. These partial
constructors select those rows from finite requests or a registered client's actual
interactions. Unique registered channel names justify the executable selection.
-/

@[expose] public section

open Clean

open Circuit Air.Flat

namespace Clean.Air.Flat.Ensemble
variable {F : Type} [FiniteField F] {Public : TypeMap} [ProvableType Public]
    (ens : Ensemble F Public) (ch : RawChannel F)

/-- Name selection of an evaluated ledger agrees with typed selection for two registered channels. -/
private theorem filter_name_eq (ledger : List (Interaction F)) (registered : ch ∈ ens.channels)
    (onRegistry : ∀ i ∈ ledger, i.channel ∈ ens.channels) :
    letI := Classical.decEq (RawChannel F)
    ledger.filter (fun i => i.channel.name == ch.name) = ledger.filter (fun i => decide (i.channel = ch)) := by
  classical
  apply List.filter_congr
  intro i member
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff]
  exact ⟨List.inj_on_of_nodup_map ens.unique_channel_names (onRegistry i member) registered,congrArg RawChannel.name⟩

/-- A registered physical table can select its own typed ledger by executable channel name. -/
theorem table_filter_name (client : Air.Flat.Table F) (actual : client.component ∈ ens.tables) (registered : ch ∈ ens.channels) :
    client.interactions.filter (fun i => i.channel.name == ch.name) = client.interactionsWith ch := by
  classical
  rw [Air.Flat.Table.interactionsWith_eq_filter]
  exact filter_name_eq ens ch _ registered fun i member =>
    ens.tables_channels _ actual (client.channel_mem_channels_of_mem_interactions i member)

/-- The evaluated public verifier can use the same executable channel selection as its tables. -/
theorem verifier_filter_name (env : Environment F) (registered : ch ∈ ens.channels) :
    (ens.verifierOperations.interactionValues env).filter (fun i => i.channel.name == ch.name) =
      ens.verifierOperations.interactionValuesWith ch env := by
  classical
  rw [Operations.interactionValuesWith_eq_filter]
  apply filter_name_eq ens ch _ registered
  intro i member
  obtain ⟨a,used,rfl⟩ := List.mem_map.mp member
  rw [AbstractInteraction.eval_channel]
  change a ∈ ens.verifier.operations.circuitOperations.interactions at used
  rw [Verifier.Operations.circuitOperations_interactions] at used
  exact ens.verifier_channels (Verifier.Operations.channel_mem_of_mem_interactions used)

end Clean.Air.Flat.Ensemble

namespace Clean.StaticTable
variable {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row]

/-- Route a list of typed requests to eligible fixed rows and fill their physical counts. -/
def countedPayload? (t : StaticTable F Row) (ch : Channel F Row)
    (valid : ∀ r, t.Spec r → ∀ data, ch.Guarantees r data) (bounded : t.height < UInt64.size)
    (requests : List (Row F)) (data : ProverData F) : Option (Air.Flat.Table F) :=
  let ids := requests.mapM fun r => t.readerIndex? (toElements (⟨r,1⟩ : Entry Row F)).toArray
  ids.map fun slots => t.buildPayload ch valid bounded (fun i => ((ReaderCounts.counts slots)[i] : F)) data

/-- Covered payloads select exactly the original physical assignments, including duplicates. -/
theorem countedPayload?_of_covered (t : StaticTable F Row) (ch : Channel F Row)
    (valid : ∀ r, t.Spec r → ∀ data, ch.Guarantees r data) (bounded : t.height < UInt64.size)
    (rs : List (Row F)) (covered : ∀ r ∈ rs, t.Spec r) (data : ProverData F) :
    t.countedPayload? ch valid bounded rs data = some (t.countedPayload ch valid bounded rs covered data) := by
  let pick := fun r : Row F => t.readerIndex? (toElements (⟨r,1⟩ : Entry Row F)).toArray
  have ready (r : Row F) (m : r ∈ rs) : (pick r).isSome := by
    obtain ⟨i,h,_⟩ := t.readerIndex?_complete ⟨r,1⟩ (covered r m) rfl
    exact Option.isSome_iff_exists.mpr ⟨i,h⟩
  have located := List.mapM_option_eq_attach_map pick rs ready
  change rs.mapM pick = some (t.requestSlots rs covered) at located
  change (rs.mapM pick).map _ = _
  rw [located]
  rfl

/-- Count each active pull of the registered membership channel in the physical client. -/
def countedMembership? (t : StaticTable F Row) (bounded : t.height < UInt64.size)
    (client : Air.Flat.Table F) (data : ProverData F) : Option (Air.Flat.Table F) :=
  let ledger := client.interactions.filter fun i => i.channel.name == t.channel.name
  (t.readers? ledger).map fun ids => t.buildMembership bounded (fun i => ((ReaderCounts.counts ids)[i] : F)) data

/-- Every counted membership output uses the original fixed provider's component. -/
theorem countedMembership?_component (t : StaticTable F Row) (bounded : t.height < UInt64.size)
    {client fixed : Air.Flat.Table F} {data : ProverData F} (made : t.countedMembership? bounded client data = some fixed) :
    fixed.component = t.component bounded := by
  unfold countedMembership? at made
  obtain ⟨ids,_,rfl⟩ := Option.map_eq_some_iff.mp made
  rfl

/-- Registered channel names recover the complete typed physical ledger before counting. -/
theorem countedMembership?_of_registered {Public : TypeMap} [ProvableType Public] (ens : Ensemble F Public)
    (t : StaticTable F Row) (bounded : t.height < UInt64.size) (client : Air.Flat.Table F) (data : ProverData F)
    (actual : client.component ∈ ens.tables) (registered : t.channel.toRaw ∈ ens.channels)
    {ids : List (Fin t.height)} (selected : t.readers? (client.interactionsWith t.channel.toRaw) = some ids) :
    t.countedMembership? bounded client data = some (t.buildMembership bounded (fun i => ((ReaderCounts.counts ids)[i] : F)) data) := by
  have ledger := ens.table_filter_name t.channel.toRaw client actual registered
  rw [Channel.toRaw_name] at ledger
  simp only [countedMembership?,ledger,selected,Option.map_some]

end Clean.StaticTable
