module

public import SP1Clean.Export.SnapshotMembershipRegistry
import SP1Clean.Soundness.HostFinalMemoryTransport
import SP1Clean.Export.SpatialReadLedgerRegistry
import SP1Clean.Export.WriteSupervisorInventory

/-! # Registered physical participants of the three final Memory protocols

Each complete-value receipt pairs a published finalizer with its own target checker.
The tagged-change protocol pairs the two target checkers with the verifier.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.FinalMemoryLedgers

open Circuit Air.Flat Semantics Machine Soundness TraceGen Channels
open WriteSourceRegistry WriteObservationAssembly WriteProbe WriteProbe.AccessInventory

/-- The two complete records and the common tagged change protocol. -/
inductive Kind where
  | value (ram : Bool)
  | changes

namespace Kind

/-- Actual channel in the registered assembly. -/
@[expose] def channel : Kind → RawChannel SP1Field
  | .value ram => (FinalMemoryValue.channel ram).toRaw
  | .changes => FinalMemoryChange.channel.toRaw

/-- Physical slot of the first contributing table. -/
@[expose] def first : Kind → Nat
  | .value ram => if ram then 4 else 3
  | .changes => WriteMixedFixedResources.position (.check false)

/-- Physical slot of the second contributing table. -/
@[expose] def second : Kind → Nat
  | .value ram => WriteMixedFixedResources.position (.check ram)
  | .changes => WriteMixedFixedResources.position (.check true)

/-- The public snapshot comparison contributes one pull for each changed tagged word. -/
@[expose] def demand (ctx : InstalledAssembly.Context) : Kind → List (Interaction SP1Field)
  | .changes => (ctx.source.sail.memorySnapshot.changes ctx.target.sail.memorySnapshot).map
      (fun loc => FinalMemoryChange.channel.pulledValue (FinalMemoryChange.encode loc))
  | .value _ => []

end Kind

private def quiet (k : Kind) (c : Component SP1Field) := !(c.circuit.channels.map RawChannel.name).contains k.channel.name

private theorem silent {k : Kind} {c : Component SP1Field} (off : quiet k c = true) : k.channel ∉ c.circuit.channels := by
  intro used
  have named := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)
  change (!_) = true at off
  rw [named] at off
  contradiction

private def names := ["SP1FinalRamValue","SP1FinalRegisterValue","SP1FinalMemoryChange"]
private def quietAll (c : Component SP1Field) := (c.circuit.channels.map RawChannel.name).all (!names.contains ·)

private theorem all_silent {k : Kind} {c : Component SP1Field} (off : quietAll c = true) : k.channel ∉ c.circuit.channels := by
  intro used
  have found := List.all_eq_true.mp off _ (List.mem_map_of_mem (f := RawChannel.name) used)
  rcases k with ⟨_|_⟩ | _ <;> contradiction

private theorem ordinary (id : Source) (inside : 6 ≤ position id) : quietAll (original (p := SP1Prime) id) = true := by
  cases id with
  | ordinary chip => cases chip <;> rfl
  | host f => cases f with
    | ecall => rfl
    | word last => cases last <;> rfl
  | refresh => rfl
  | finalizer ram => cases ram <;> contradiction

private theorem control (id : WriteMixedControlTables.Index) : quietAll (WriteMixedControlTables.component id) = true := by
  rcases id with _ | _ | _ | _ | _ | (_|_) <;> rfl

private theorem host (id : WriteMixedHostTables.Index) : quietAll (WriteMixedHostTables.component id) = true := by
  rcases id with ⟨d, _ | s⟩ | i
  · cases d <;> rfl
  · cases d <;> rfl
  · fin_cases i <;> rfl

private theorem byte (id : ByteProviderDemand.Id) : quietAll (ByteProviderDemand.component (p := SP1Prime) id) = true := by
  rcases id with op | width
  · cases op <;> rfl
  · rfl

private theorem fixed (ctx : InstalledAssembly.Context) (k : Kind) (id : WriteMixedFixedResources.Index)
    (nc : WriteMixedFixedResources.position id ≠ k.first)
    (nb : WriteMixedFixedResources.position id ≠ k.second) :
    k.channel ∉ (WriteMixedFixedResources.component ctx.image ctx.source ctx.target id).circuit.channels := by
  cases id with
  | program =>
    apply all_silent
    change ((FixedProgramProvider.Preprocessed.circuit (p := SP1Prime) ctx.image).channels.map RawChannel.name).all _ = true
    rw [FixedProgramProvider.Preprocessed.circuit_channels]
    rfl
  | hint word => cases word <;> exact all_silent rfl
  | permission fixed =>
    cases fixed <;> apply all_silent
    all_goals change (((ctx.image.writePermissionTable (p := SP1Prime)).name :: _).all _) = true
    all_goals rw [ProgramImage.writePermissionTable]; rfl
  | check target | final target | initial target =>
    cases target <;> rcases k with ⟨_|_⟩ | _ <;> first
      | exact False.elim (nc rfl)
      | exact False.elim (nb rfl)
      | apply silent; first | rfl | change (!([(ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name].contains _)) = true; rw [MemorySnapshot.registerTable]; rfl

private theorem original_scope (ctx : InstalledAssembly.Context) {n : ℕ} (inside : 6 ≤ n)
    (k : Kind) (nc : n ≠ k.first) (nb : n ≠ k.second) {c : Component SP1Field}
    (atSlot : (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).tables[n]? = some c) :
    k.channel ∉ c.circuit.channels := by
  exact supervisorCases inside atSlot
    (fun i c => 6 ≤ i → i ≠ k.first → i ≠ k.second → k.channel ∉ c.circuit.channels)
    (fun id h _ _ => all_silent (ordinary id h)) (fun id _ _ _ => all_silent (host id))
    (fun id _ => fixed ctx k id) (fun id _ _ _ => all_silent (control id)) (fun i _ _ _ => all_silent (byte _)) inside nc nb

private theorem early (ctx : InstalledAssembly.Context) (k : Kind) (i : Fin 6) (nc : i.val ≠ k.first)
    (c : Component SP1Field) (located : (OrderedGaps.assembly ctx).tables[i.val]? = some c) :
    k.channel ∉ c.circuit.channels := by
  let s := ctx.source.sail.memorySnapshot
  have head : ((OrderedGaps.assembly ctx).tables.take 6)[i.val]? = some c := by rw [List.getElem?_take_of_lt i.isLt,located]
  rw [OrderedGaps.boundary_layout] at head
  change (([OrderedMemoryGapProviders.component s .registers,OrderedMemoryGapProviders.component s .ram,
    OrderedMemoryGapProviders.component s .terminal] ++ (OrderedGaps.finalComponents ++ _)).take 6)[i.val]? = some c at head
  fin_cases i <;> simp only [OrderedGaps.finalComponents,List.cons_append,List.nil_append,List.take_succ_cons,List.take_zero,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at head <;> subst c
  all_goals rcases k with ⟨_|_⟩ | _ <;> first
    | exact False.elim (nc rfl)
    | exact all_silent rfl
    | apply silent; first | rfl | change (!((ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name :: _).contains _) = true; rw [MemorySnapshot.registerTable]; rfl

/-- Every physical table outside the two registered contributors is silent. -/
theorem outside (ctx : InstalledAssembly.Context) {n : ℕ} (k : Kind)
    (nc : n ≠ k.first) (nb : n ≠ k.second)
    {c : Component SP1Field} (located : (OrderedGaps.assembly ctx).tables[n]? = some c) :
    k.channel ∉ c.circuit.channels := by
  by_cases inside : n < 6
  · exact early ctx k ⟨n,inside⟩ nc c located
  rcases ordered_component_cases ctx (by omega) located with found | ⟨id, pos, rfl⟩ | obs | rfl
  · exact original_scope ctx (by omega) k nc nb found
  · intro used
    rcases publisher_channels id used with old | added
    · exact all_silent (ordinary id (pos.symm ▸ (by omega : 6 ≤ n))) old
    · exact (ne_of_apply_ne RawChannel.name (by rcases k with ⟨_|_⟩ | _ <;> decide)) added
  · have all : (tables ctx.source ctx.target).all quietAll = true := rfl
    exact all_silent (List.all_eq_true.mp all _ obs)
  · exact all_silent rfl

/-- Original inventory positions on the undecorated channel list. -/
theorem registered (ctx : InstalledAssembly.Context) (k : Kind) :
    k.channel ∈ (NativeShard.assembly ctx).channels := by
  rcases k with ⟨_|_⟩ | _
  · exact List.mem_of_getElem? (i := 42) rfl
  · exact List.mem_of_getElem? (i := 43) rfl
  · exact List.mem_of_getElem? (i := 44) rfl

/-- Exact verifier terms at every environment, including the unbounded list of changed locations. -/
theorem verifier (ctx : InstalledAssembly.Context) (k : Kind) (env : Environment SP1Field) :
    (OrderedGaps.assembly ctx).verifierOperations.interactionValuesWith k.channel env = k.demand ctx := by
  let pre := preprocessing ctx.image ctx.source ctx.target ctx.rebasedHintQueue
  let orig := HostFinalMemory.Installed (p := SP1Prime) ctx.image ctx.source ctx.target ctx.rebasedHintQueue
  have separate (c : RawChannel SP1Field) (ne : c.name ≠ k.channel.name) : c ≠ k.channel := ne_of_apply_ne RawChannel.name ne
  have inPre : k.channel ∈ pre.channels := by
    rcases k with ⟨_|_⟩ | _
    · exact List.mem_of_getElem? (i := 42) rfl
    · exact List.mem_of_getElem? (i := 43) rfl
    · exact List.mem_of_getElem? (i := 44) rfl
  rw [public_verifier_values ctx k.channel env inPre (separate _ (by rcases k with ⟨_|_⟩ | _ <;> decide))
    (separate _ (by rcases k with ⟨_|_⟩ | _ <;> decide))]
  change (HostObserved.ensemble ctx.image ctx.source ctx.target ctx.rebasedHintQueue).verifierOperations.interactionValuesWith k.channel env = _
  rw [HostObserved.verifier_interactions,ite_eq_right (separate _ (by rcases k with ⟨_|_⟩ | _ <;> decide)).symm,List.append_nil]
  change ((SailBoundary.checker ctx.source ctx.target).install orig).verifierOperations.interactionValuesWith k.channel env = _
  have core : k.channel ∈ HostLocalCore.registry (p := SP1Prime) ctx.image ctx.source
      (HintReadWordChip.stateChannel.toRaw :: HostFinalMemory.sourceChannels ctx.target.sail.memorySnapshot) := by
    rcases k with ⟨_|_⟩ | _
    · exact List.mem_of_getElem? (i := 22) rfl
    · exact List.mem_of_getElem? (i := 23) rfl
    · exact List.mem_of_getElem? (i := 24) rfl
  rw [PublicVerifier.install_verifier_interactions_of_mem _ orig env _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ core)))]
  have privateChannel : k.channel ∈ HostFinalMemory.privateChannels (p := SP1Prime) ctx.target.sail.memorySnapshot := by
    rcases k with ⟨_|_⟩ | _ <;> simp [Kind.channel,HostFinalMemory.privateChannels]
  have emitted : orig.verifierOperations.interactionValuesWith k.channel env = _ :=
    HostFinalMemory.private_verifier_values env k.channel privateChannel
  rw [emitted]
  cases k with
  | changes => simp only [Kind.channel,Kind.demand,↓reduceIte]
  | value ram =>
    have off : (FinalMemoryValue.channel (p := SP1Prime) ram).toRaw ≠ FinalMemoryChange.channel.toRaw :=
      ne_of_apply_ne RawChannel.name (by cases ram <;> decide)
    simp only [Kind.channel,Kind.demand,off,↓reduceIte]

end SP1Clean.Export.NativeShard.SpatialReads.FinalMemoryLedgers
