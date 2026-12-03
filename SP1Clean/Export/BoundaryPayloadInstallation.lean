import SP1Clean.Export.BoundaryPayloadSources
import SP1Clean.Native.Operations.BoundaryPayloadEndpoints

/-! # The native verifier with all three live resource checks

Thirteen previously installed components publish their actual RAM or host
changes. Five additional tables convert them to byte counts, group them at
retirement, apply the signed update, and bind both complete boundary sizes.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics BoundaryPayload

private abbrev F := ZMod SP1Prime
variable (ctx : InstalledAssembly.Context)

/-- The six added raw ledgers, in verifier registration order. -/
def channels : List (RawChannel F) :=
  [ramChannel.toRaw,headerChannel.toRaw,contributionChannel.toRaw,prefixChannel.toRaw,summaryChannel.toRaw,cutChannel.toRaw]

private def names : List HintPeaks.NewName := [.payloadRam,.payloadHost,.payloadContribution,.payloadPrefix,.payloadSummary,.payloadCut]

private theorem fresh {s : String} (member : s ∈ names.map HintPeaks.NewName.text) :
    s ∉ (prior ctx).channels.map (·.name) ∧ s ∉ (prior ctx).tables.map (·.circuit.name) := by
  obtain ⟨n,known,rfl⟩ := List.mem_map.mp member
  have old := HintPeaks.absent_channels ctx n
  have oldTables := HintPeaks.absent_tables ctx n
  have disjoint : n.text ∉ [HintPeaks.NewName.ticket.text,HintPeaks.NewName.lookup.text,HintPeaks.NewName.fixed.text,HintPeaks.NewName.fresh.text] := by
    cases n <;> first | exact of_decide_eq_true rfl | contradiction
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at disjoint
  constructor
  · change n.text ∉ HintPeaks.NewName.ticket.text :: HintPeaks.NewName.lookup.text :: _
    simp only [List.mem_cons,not_or]
    exact ⟨disjoint.1,disjoint.2.1,old⟩
  · rw [(HintPeaks.appended ctx).tables,List.map_append,List.mem_append,not_or,HintPeaks.marked_names]
    exact ⟨oldTables,fun mem => by
      change n.text ∈ [HintPeaks.NewName.fixed.text,HintPeaks.NewName.fresh.text] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      exact mem.elim disjoint.2.2.1 disjoint.2.2.2⟩

/-- None of the six newly installed ledgers shadows a prior registered protocol. -/
theorem channels_fresh (s : String) (member : s ∈ channels.map RawChannel.name) :
    s ∉ (prior ctx).channels.map RawChannel.name := (fresh ctx member).1

/-- The source is selected by its original physical position, independently of its private input. -/
def atPosition (i : ℕ) : Option Publisher := publishers.find? (fun f => position f == i)

/-- Replace only the mandatory source ports, retaining all of their previous traffic. -/
def decorate (i : ℕ) (old : Component F) := (atPosition i).elim old (publisher ctx)

/-- Recover the original physical position from source selection. -/
theorem position_of_atPosition {i : ℕ} {f : Publisher} (found : atPosition i = some f) : position f = i :=
  eq_of_beq (List.find?_some (p := fun candidate => position candidate == i) found)

private theorem marked_names : ((prior ctx).tables.mapIdx (decorate ctx)).map (·.circuit.name) =
    (prior ctx).tables.map (·.circuit.name) := by
  apply List.ext_getElem
  · simp
  · intro i left right
    rw [List.getElem_map,List.getElem_map,List.getElem_mapIdx]
    unfold decorate
    cases found : atPosition i with
    | none => rfl
    | some f =>
      have installed := original_at ctx f
      rw [position_of_atPosition found,List.getElem?_eq_getElem (by simpa using right)] at installed
      exact (sameRows ctx f).name.trans (congrArg (fun c : Component F => c.circuit.name) (Option.some.inj installed).symm)

private theorem publisher_roles (f : Publisher) {ch : RawChannel F}
    (used : ch ∈ (publisher ctx f).circuit.channels) :
    ch ∈ (original ctx f).circuit.channels ∨ ch ∈ channels := by
  cases f with
  | inl ram =>
    rcases Receipt.channel_of_receipt (RamSources.original ram).circuit ramChannel (fun _ _ => trivial)
      (RamSources.projection ram) used with h | rfl
    · exact Or.inl h
    · exact Or.inr List.mem_cons_self
  | inr host =>
    rcases Receipt.channel_of_receipt (HostSources.original (HostResources.names ctx) host).circuit headerChannel
      (fun _ _ => trivial) (HostSources.projection _ host) used with h | rfl
    · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)

attribute [local irreducible] HintPeaks.assembly atPosition publisher

/-- The original table order with the six fresh channel names and all thirteen publishers. -/
def marked : Ensemble F SP1PublicIO :=
  let old := prior ctx
  { old with
    tables := old.tables.mapIdx (decorate ctx)
    channels := channels ++ old.channels
    unique_names := by
      rw [marked_names ctx]
      exact old.unique_names
    unique_channel_names := by
      rw [List.map_append,List.nodup_append]
      refine ⟨by change (names.map HintPeaks.NewName.text).Nodup; decide,old.unique_channel_names,?_⟩
      intro a inNew b inOld eq
      subst b
      exact (fresh ctx inNew).1 inOld
    verifier_channels := fun _ used => List.mem_append_right _ (old.verifier_channels used)
    tables_channels := by
      intro t mem ch used
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
      rw [List.getElem_mapIdx] at used
      unfold decorate at used
      cases found : atPosition i with
      | none =>
        rw [found] at used
        exact List.mem_append_right _ (old.tables_channels _ (List.getElem_mem ..) used)
      | some f =>
        rw [found] at used
        rcases publisher_roles ctx f used with prior | added
        · exact List.mem_append_right _ (old.tables_channels _ (List.mem_of_getElem? (original_at ctx f)) prior)
        · exact List.mem_append_left _ added }

/-- All resource-specific dynamic and fixed tables for the complete payload. -/
def extra : List (Component F) :=
  [ramComponent,hostComponent,partComponent,retirementComponent ctx.limits.boundaryBytes,
    endpointsComponent ctx.limits.boundaryBytes (ctx.source.resources .boundaryBytes) (ctx.target.resources .boundaryBytes)]

private theorem extra_names : (extra ctx).map (·.circuit.name) =
    ([.payloadRam,.payloadHost,.payloadContribution,.payloadSummary,.payloadCut] : List HintPeaks.NewName).map HintPeaks.NewName.text := rfl

/-- Every added component interacts only with the six new ledgers. -/
theorem extra_registered {t : Component F} (member : t ∈ extra ctx) : t.circuit.channels ⊆ channels := by
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  all_goals
    intro ch used
    first
    | change ch ∈ [ramChannel.toRaw] ++ [ramChannel.toRaw,contributionChannel.toRaw] at used
    | change ch ∈ [headerChannel.toRaw] ++ [headerChannel.toRaw,contributionChannel.toRaw] at used
    | change ch ∈ [contributionChannel.toRaw,prefixChannel.toRaw] ++ [contributionChannel.toRaw,prefixChannel.toRaw,summaryChannel.toRaw] at used
    | change ch ∈ [summaryChannel.toRaw,cutChannel.toRaw] ++ [summaryChannel.toRaw,prefixChannel.toRaw,cutChannel.toRaw] at used
    | change ch ∈ [cutChannel.toRaw] ++ [cutChannel.toRaw] at used
    simp only [channels,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at used ⊢
    tauto

/-- The physical ensemble checking signed boundary payload changes at semantic cuts. -/
def assembly : Ensemble F SP1PublicIO :=
  let old := marked ctx
  { old with
    tables := old.tables ++ extra ctx
    unique_names := by
      rw [List.map_append,List.nodup_append,extra_names]
      refine ⟨old.unique_names,by decide,?_⟩
      intro a oldMem b newMem equal
      subst b
      have known : a ∈ names.map HintPeaks.NewName.text := by
        simp only [names,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at newMem ⊢
        tauto
      change a ∈ ((prior ctx).tables.mapIdx (decorate ctx)).map _ at oldMem
      rw [marked_names] at oldMem
      exact (fresh ctx known).2 oldMem
    tables_channels := by
      intro t mem ch used
      rcases List.mem_append.mp mem with existing | added
      · exact old.tables_channels t existing used
      · exact List.mem_append_left _ (extra_registered ctx added used) }

/-- The physical inventory is exactly the prior 125 arrays and five checked additions. -/
theorem table_count : (assembly ctx).tables.length = 130 := by
  change ((prior ctx).tables.mapIdx (decorate ctx) ++ extra ctx).length = _
  rw [List.length_append,List.length_mapIdx,HintPeaks.table_count]
  rfl

/-- All original channels remain registered alongside the six new signed ledgers. -/
theorem channel_count : (assembly ctx).channels.length = 70 := by
  change (channels ++ (prior ctx).channels).length = _
  rw [List.length_append,HintPeaks.channel_count]
  rfl

end SP1Clean.Export.NativeShard.SpatialReads.Payload
