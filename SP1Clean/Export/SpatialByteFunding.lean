import SP1Clean.Export.CumulativeCompilation
import SP1Clean.Export.SpatialByteCapacity
import SP1Clean.Export.WriteByteLedger

/-! # Rebuilding the Byte providers from the complete spatial witness

The 123-table assembly retains the original six Byte providers and seventeen Range
providers in order. Rebuilding that window from the verifier and every remaining
physical table balances the Byte channel under the same public input.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.ByteFunding

open Circuit Air.Flat Semantics Soundness Channels ByteProviderDemand LookupAccessList
private abbrev F := ZMod SP1Prime
private abbrev byte := (byteChannel (p := SP1Prime)).toRaw

variable (ctx : InstalledAssembly.Context)

private theorem provider_at (pos : Fin 23) :
    (withCumulativeResources ctx).tables[32 + pos.val]? =
      some (ByteProviderDemand.component (p := SP1Prime) (WriteByteProviderInstallation.provider pos)) := by
  let last := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  let src := WriteSourceRegistry.withSources ctx.image ctx.source ctx.target last
  have size : src.tables.length = 98 := by
    rw [show src.tables = _ from WriteSourceRegistry.tables_eq ..,List.length_mapIdx,WriteSourceRegistry.base_length]
  have off := (WriteByteProviderInstallation.window ctx.image ctx.source ctx.target last pos).1
  have inside : 32 + pos.val < src.tables.length := by rw [size]; omega
  rw [resource_component_at ctx _ (by omega) (by omega) (by omega),retained_at ctx (by omega) (by omega),original_components]
  change ((src.tables ++ _) ++ [_])[32 + pos.val]? = _
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),List.getElem?_append_left inside,
    show src.tables = _ from WriteSourceRegistry.tables_eq ..,List.getElem?_mapIdx,
    WriteByteProviderInstallation.registered ctx.image ctx.source ctx.target last pos,Option.map_some,
    WriteSourceRegistry.decorate,off]
  rfl

attribute [local irreducible] NativeShard.assembly assembly withEventCounter withCumulativeResources

/-- The provider window on the final registry, in the ordering used by native witness generation. -/
theorem registry_window : ((withCumulativeResources ctx).tables.drop 32).take 23 =
    (sp1ProviderTables (p := SP1Prime)).take 23 := by
  change _ = all.map (ByteProviderDemand.component (p := SP1Prime))
  apply List.ext_getElem
  · rw [List.length_take,List.length_drop,withCumulativeResources_count,List.length_map]
    rfl
  · intro i hl hr
    have bound : i < 23 := by rw [List.length_map] at hr; exact hr
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hl,← List.getElem?_eq_getElem hr,List.getElem?_take_of_lt bound,
      List.getElem?_drop,List.getElem?_map,List.getElem?_eq_getElem (show i < all.length from bound)]
    exact provider_at ctx ⟨i,bound⟩

private theorem parts {α : Type*} (ts : List α) :
    ts.take 32 ++ ((ts.drop 32).take 23 ++ ts.drop 55) = ts := by
  have tail := List.take_append_drop 23 (ts.drop 32)
  rw [List.drop_drop] at tail
  rw [show 55 = 32 + 23 by decide,tail,List.take_append_drop]

variable (w : EnsembleWitness (withCumulativeResources ctx))

/-- Every Byte occurrence outside the provider window, including verifier traffic and padding. -/
noncomputable def readers : List (Interaction F) :=
  w.verifierInteractionsWith byte ++ (w.tables.take 32 ++ w.tables.drop 55).flatMap (·.interactionsWith byte)

private theorem on_byte : ∀ i ∈ readers ctx w, i.channel = byte := by
  intro i seen
  rcases List.mem_append.mp seen with seen | seen
  · obtain ⟨a,member,rfl⟩ := List.mem_map.mp seen
    exact Operations.channel_eq_of_mem_interactionsWith member
  · obtain ⟨t,_,member⟩ := List.mem_flatMap.mp seen
    exact t.channel_eq_of_mem_interactionsWith member

variable (typed : WriteByteConsumers.Reads (readers ctx w))

/-- Native provider rows generated from the literal demand and its natural per-message tallies. -/
noncomputable def providers : List (Table F) :=
  ByteProviderDemand.tables (requested (readers ctx w)) (readerCount (readers ctx w))
    (requested_servable _ (fun i m => (typed i m).2)) w.data

private theorem providers_components : (providers ctx w typed).map Table.component =
    (sp1ProviderTables (p := SP1Prime)).take 23 := tables_components ..

/-- Replace just the registered provider window and commit the complete resulting array list. -/
noncomputable def replace : EnsembleWitness (withCumulativeResources ctx) :=
  EnsembleWitness.ofTables _ (w.tables.take 32 ++ (providers ctx w typed ++ w.tables.drop 55)) w.publicInput (by
    rw [List.map_append,List.map_append,List.map_take,List.map_drop,w.tables_map_component,providers_components,
      ← registry_window ctx,parts])

/-- The regenerated physical witness retains its verifier header. -/
theorem header : (replace ctx w typed).publicInput = w.publicInput := EnsembleWitness.ofTables_publicInput ..

/-- Every physical cell outside the provider window is retained in its original order. -/
theorem arrays : (replace ctx w typed).tables.map Table.table =
    (w.tables.take 32 ++ (providers ctx w typed ++ w.tables.drop 55)).map Table.table := by
  simp only [replace,EnsembleWitness.ofTables_tables,withDerivedData_map_table]

private theorem generated_heights (requests : List LookupKey) (count : LookupKey → ℕ)
    (valid : ∀ k ∈ requests, ByteServable k) (data : ProverData F) :
    (ByteProviderDemand.tables requests count valid data).map Table.length =
      all.map (fun id => WitnessGeneration.demandHeight (keys requests id).length) := by
  unfold ByteProviderDemand.tables
  rw [List.map_map]
  exact List.map_congr_left fun id _ => table_height requests count valid data id

/-- The 123 physical heights after replacement, with each regenerated height computed from
the distinct keys requested of that particular provider. -/
theorem heights : (replace ctx w typed).heights =
    w.heights.take 32 ++ ((all.map fun id => WitnessGeneration.demandHeight
      (keys (requested (readers ctx w)) id).length) ++ w.heights.drop 55) := by
  have raw := congrArg (List.map List.length) (arrays ctx w typed)
  change (replace ctx w typed).tables.map Table.length = _
  simp only [List.map_map] at raw
  change (replace ctx w typed).tables.map Table.length =
    (w.tables.take 32 ++ (providers ctx w typed ++ w.tables.drop 55)).map Table.length at raw
  rw [raw,List.map_append,List.map_append,List.map_take,List.map_drop]
  exact congrArg (fun xs => w.heights.take 32 ++ (xs ++ w.heights.drop 55))
    (generated_heights (requested (readers ctx w)) (readerCount (readers ctx w))
      (requested_servable _ (fun i m => (typed i m).2)) w.data)

include typed in
/-- Every regenerated provider height fits its native opcode or range domain. -/
theorem provider_height_le (id : Id) : WitnessGeneration.demandHeight (keys (requested (readers ctx w)) id).length ≤
    2 ^ operandBits id := by
  rw [← height (requested (readers ctx w)) (readerCount (readers ctx w)) id]
  exact height_bound _ _ _ (requested_servable _ (fun i m => (typed i m).2))

/-- At every index outside the provider window the exact committed row array is preserved. -/
theorem slot_arrays (i : ℕ) (outside : i < 32 ∨ 55 ≤ i) :
    ((replace ctx w typed).tables.map Table.table)[i]? = (w.tables.map Table.table)[i]? := by
  have size := w.same_length.symm.trans (withCumulativeResources_count ctx)
  have front : (w.tables.take 32).length = 32 := by rw [List.length_take,size]; rfl
  have bank : (providers ctx w typed).length = 23 :=
    (List.length_map _).symm.trans (congrArg List.length (providers_components ctx w typed))
  rw [arrays,List.getElem?_map,List.getElem?_map]
  rcases outside with before | after
  · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt before]
  · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),List.getElem?_drop]
    rw [show 55 + (i - (w.tables.take 32).length - (providers ctx w typed).length) = i by omega]

/-- A nonprovider table retains its full ordered ledger on every channel at its original slot. -/
theorem slot_ledger (i : ℕ) (outside : i < 32 ∨ 55 ≤ i) (ch : RawChannel F) :
    ((replace ctx w typed).tables[i]?).map (·.interactionsWith ch) =
      (w.tables[i]?).map (·.interactionsWith ch) := by
  let new := replace ctx w typed
  have cells := slot_arrays ctx w typed i outside
  have components := congrArg (fun cs : List (Component F) => cs[i]?)
    (new.tables_map_component.trans w.tables_map_component.symm)
  have size : new.tables.length = w.tables.length := new.same_length.symm.trans w.same_length
  rw [List.getElem?_map,List.getElem?_map] at cells components
  change (new.tables[i]?).map _ = _
  by_cases inside : i < w.tables.length
  · have inside' : i < new.tables.length := by omega
    change (new.tables[i]?).map _ = _ at cells
    rw [List.getElem?_eq_getElem inside',List.getElem?_eq_getElem inside,Option.map_some,Option.map_some] at cells components ⊢
    exact congrArg some (Table.interactionsWith_eq_of_rows _ _ ch (Option.some.inj cells)
      (congrArg (fun c : Component F => c.operations.interactionsWith ch) (Option.some.inj components)))
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

/-- Rebuilding the providers leaves the complete demand unchanged. Even at the new
canonical environment, the public verifier and every original client issue the same reads. -/
theorem readers_replace : readers ctx (replace ctx w typed) = readers ctx w := by
  let new := replace ctx w typed
  have cell (i : ℕ) (outside : i < 32 ∨ 55 ≤ i) :
      (new.tables.map (·.interactionsWith byte))[i]? = (w.tables.map (·.interactionsWith byte))[i]? := by
    simpa only [List.getElem?_map] using slot_ledger ctx w typed i outside byte
  have first : (new.tables.take 32).map (·.interactionsWith byte) = (w.tables.take 32).map (·.interactionsWith byte) := by
    rw [List.map_take,List.map_take]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take]
    split
    · next inside => exact cell i (Or.inl inside)
    · rfl
  have later : (new.tables.drop 55).map (·.interactionsWith byte) = (w.tables.drop 55).map (·.interactionsWith byte) := by
    rw [List.map_drop,List.map_drop]
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_drop,List.getElem?_drop]
    exact cell _ (Or.inr (by omega))
  have verifier : new.verifierInteractionsWith byte = w.verifierInteractionsWith byte := by
    apply Operations.interactionValuesWith_congr
    rfl
  change new.verifierInteractionsWith byte ++ _ = w.verifierInteractionsWith byte ++ _
  rw [verifier]
  apply congrArg (List.append _)
  change ((new.tables.take 32 ++ new.tables.drop 55).map (·.interactionsWith byte)).flatten =
    ((w.tables.take 32 ++ w.tables.drop 55).map (·.interactionsWith byte)).flatten
  simp only [List.map_append,first,later]

/-- The literal complete ledger after insertion of the regenerated window, for any channel. -/
theorem ledger (ch : RawChannel F) : (replace ctx w typed).interactionsWith ch =
    w.verifierInteractionsWith ch ++ ((w.tables.take 32).flatMap (·.interactionsWith ch) ++
      ((providers ctx w typed).flatMap (·.interactionsWith ch) ++ (w.tables.drop 55).flatMap (·.interactionsWith ch))) := by
  have verifier : (replace ctx w typed).verifierInteractionsWith ch = w.verifierInteractionsWith ch := by
    apply Operations.interactionValuesWith_congr
    rfl
  change (replace ctx w typed).verifierInteractionsWith ch ++ (replace ctx w typed).tables.flatMap _ = _
  rw [verifier]
  simp only [replace,EnsembleWitness.ofTables_tables,withDerivedData_interactionsWith,List.flatMap_append]

/-- Rebuilding the Byte providers preserves the entire ordered raw ledger on every other channel. -/
theorem other_ledger (ch : RawChannel F) (other : ch ≠ byte) :
    (replace ctx w typed).interactionsWith ch = w.interactionsWith ch := by
  have quiet (ts : List (Table F)) (reg : ts.map Table.component = (sp1ProviderTables (p := SP1Prime)).take 23) :
      ts.flatMap (·.interactionsWith ch) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro t seen
    exact t.interactionsWith_nil_of_channel_not_mem
      (NativeCore.byteProvider_channel_silent _ (reg ▸ List.mem_map_of_mem (f := Table.component) seen) ch other)
  have old := quiet ((w.tables.drop 32).take 23) (by rw [List.map_take,List.map_drop,w.tables_map_component,registry_window])
  have new := quiet _ (providers_components ctx w typed)
  have original := congrArg (List.flatMap (fun t : Table F => t.interactionsWith ch)) (parts w.tables)
  rw [List.flatMap_append,List.flatMap_append,old,List.nil_append] at original
  change _ = w.verifierInteractionsWith ch ++ w.tables.flatMap _
  rw [ledger,new,List.nil_append,original]

private theorem reorder : ((replace ctx w typed).interactionsWith byte).Perm
    (readers ctx w ++ (providers ctx w typed).flatMap (·.interactionsWith byte)) := by
  rw [ledger]
  unfold readers
  simp only [List.flatMap_append,List.append_assoc]
  exact ((List.perm_append_comm ..).append_left _).append_left _

/-- The tally funds the actual signed Byte ledger, including arbitrary multiplicities and padding. -/
theorem balanced : LogUpBalanced ((replace ctx w typed).interactionsWith byte) := by
  have paid := funded_readers w.data (readers ctx w) (on_byte ctx w)
    (fun i h => (typed i h).1) (fun i h => (typed i h).2)
  intro msg
  exact (balanceOf_perm (reorder ctx w typed)).trans (paid.1 msg)

/-- The exact unweighted occurrence count includes one independently padded height per provider. -/
theorem length_eq : ((replace ctx w typed).interactionsWith byte).length = (readers ctx w).length +
    (all.map fun id => WitnessGeneration.demandHeight (keys (requested (readers ctx w)) id).length).sum :=
  (reorder ctx w typed).length_eq.trans ((funded_readers w.data _ (on_byte ctx w)
    (fun i h => (typed i h).1) (fun i h => (typed i h).2)).2)

/-- The full provider bank contributes at most 459007 rows to the actual Byte ledger. -/
theorem length_le : ((replace ctx w typed).interactionsWith byte).length ≤ (readers ctx w).length + 459007 := by
  rw [(reorder ctx w typed).length_eq,List.length_append]
  exact Nat.add_le_add_left (supply_height_le ..) _

/-- Every retained and regenerated row satisfies its local constraints in the common final environment. -/
theorem constraints (prior : w.Constraints) : (replace ctx w typed).Constraints := by
  apply EnsembleWitness.ofTables_constraints
  · rw [withCumulativeResources]
    have eventFree : LookupFree (withEventCounter ctx).tables := by
      rw [withEventCounter]
      exact ProgramCounterInstallation.assembly_lookupFree _ _ _ _ (spatial_lookupFree ctx)
    exact ((CumulativeInstallation.retained _ (dispatchSlot ctx)).lookupFree eventFree).append
      (CumulativeInstallation.extra_lookupFree _ #v[ctx.limits.readBytes] (by decide))
  · intro t seen
    rcases List.mem_append.mp seen with front | tail
    · exact prior t (List.mem_of_mem_take front)
    rcases List.mem_append.mp tail with provider | back
    · obtain ⟨id,_,rfl⟩ := List.mem_map.mp provider
      exact (ByteProviderDemand.table_valid ..).1
    · exact prior t (List.mem_of_mem_drop back)

end SP1Clean.Export.NativeShard.SpatialReads.ByteFunding
