module

public import SP1Clean.Export.SpatialOriginalSlots
import SP1Clean.Export.WriteByteLedger
import SP1Clean.Export.OrderedSnapshotClients
import SP1Clean.Soundness.CoreTableProjection

/-! # Rebuilding the Byte providers from the complete spatial witness

The 123-table assembly retains the original six Byte providers and seventeen Range
providers in order. Rebuilding that window from the verifier and every remaining
physical table balances the Byte channel under the same public input.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.ByteFunding

open Circuit Air.Flat Semantics Soundness Channels ByteProviderDemand LookupAccessList

variable (ctx : InstalledAssembly.Context)

private theorem provider_at (pos : Fin 23) :
    (withCumulativeResources ctx).tables[32 + pos.val]? =
      some (ByteProviderDemand.component (p := SP1Prime) (WriteByteProviderInstallation.provider pos)) := by
  let i : Fin 98 := ⟨32 + pos.val, by omega⟩
  exact (original_component_at ctx i (by dsimp only [i]; omega) (by dsimp only [i]; omega)).trans
    (WriteByteProviderInstallation.source_registered ctx.image ctx.source ctx.target
      ctx.rebasedHintQueue pos)

attribute [local irreducible] NativeShard.assembly assembly withEventCounter withCumulativeResources

/-- The provider window on the final registry, in the ordering used by native witness generation. -/
theorem registry_window : ((withCumulativeResources ctx).tables.drop 32).take 23 =
    (sp1ProviderTables (p := SP1Prime)).take 23 :=
  WriteByteProviderInstallation.window_of_registered (provider_at ctx)

/-- The 23 ordered Byte providers replaced by both native and proof-driven funding. -/
@[expose] def providerWindow :
    TableWindow (withCumulativeResources ctx).tables ((sp1ProviderTables (p := SP1Prime)).take 23) where
  start := 32
  count := 23
  inside := by rw [withCumulativeResources_count]; decide
  registered := registry_window ctx

variable (w : EnsembleWitness (withCumulativeResources ctx))

/-- Install a bank in the verified order. Native and proof-driven funding share this
constructor so both retain exactly the same physical clients and public input. -/
@[expose] def installBank (bank : List (Table SP1Field))
    (roles : bank.map Table.component = (sp1ProviderTables (p := SP1Prime)).take 23) :
    EnsembleWitness (withCumulativeResources ctx) :=
  EnsembleWitness.ofTables _ ((providerWindow ctx).fill w bank) w.publicInput
    ((providerWindow ctx).components w bank roles)

/-- Every Byte occurrence outside the provider window, including verifier traffic and padding. -/
@[expose] noncomputable def readers : List (Interaction SP1Field) :=
  w.verifierInteractionsWith byteChannel.toRaw ++ (w.tables.take 32 ++ w.tables.drop 55).flatMap (·.interactionsWith byteChannel.toRaw)

private theorem on_byte : ∀ i ∈ readers ctx w, i.channel = byteChannel.toRaw := by
  intro i seen
  rcases List.mem_append.mp seen with seen | seen
  · obtain ⟨a,member,rfl⟩ := List.mem_map.mp seen
    exact Operations.channel_eq_of_mem_interactionsWith member
  · obtain ⟨t,_,member⟩ := List.mem_flatMap.mp seen
    exact t.channel_eq_of_mem_interactionsWith member

/-- The verifier, original nonproviders and observer suffix contribute in that order,
including every disabled request. The original provider bank occupies slots 32 through 54. -/
theorem readers_parts : readers ctx w =
    w.verifierInteractionsWith byteChannel.toRaw ++
      (((w.tables.take 32 ++ (w.tables.drop 55).take 43).flatMap (·.interactionsWith byteChannel.toRaw)) ++
        (w.tables.drop 98).flatMap (·.interactionsWith byteChannel.toRaw)) := by
  have tail : (w.tables.drop 55).take 43 ++ w.tables.drop 98 = w.tables.drop 55 :=
    List.drop_take_append_drop w.tables 55 43
  unfold readers
  rw [← List.flatMap_append, List.append_assoc, tail]

variable (typed : WriteByteConsumers.Reads (readers ctx w))

/-- Native provider rows generated from the literal demand and its natural per-message tallies. -/
@[expose] noncomputable def providers : List (Table SP1Field) :=
  ByteProviderDemand.tables (requested (readers ctx w)) (readerCount (readers ctx w))
    (requested_servable _ (fun i m => (typed i m).2)) w.data

private theorem providers_components : (providers ctx w typed).map Table.component =
    (sp1ProviderTables (p := SP1Prime)).take 23 := tables_components ..

/-- Replace just the registered provider window and commit the complete resulting array list. -/
@[expose] noncomputable def replace : EnsembleWitness (withCumulativeResources ctx) :=
  installBank ctx w (providers ctx w typed) (by exact providers_components ctx w typed)

/-- The regenerated physical witness retains its verifier header. -/
theorem header : (replace ctx w typed).publicInput = w.publicInput := by
  rw [replace,installBank,EnsembleWitness.ofTables_publicInput]

/-- Every physical cell outside the provider window is retained in its original order. -/
theorem arrays : (replace ctx w typed).tables.map Table.table =
    (w.tables.take 32 ++ (providers ctx w typed ++ w.tables.drop 55)).map Table.table := by
  change _ = ((providerWindow ctx).fill w (providers ctx w typed)).map Table.table
  rw [replace, installBank, EnsembleWitness.ofTables_tables, withDerivedData_map_table]

private theorem generated_heights (requests : List LookupKey) (count : LookupKey → ℕ)
    (valid : ∀ k ∈ requests, ByteServable k) (data : ProverData SP1Field) :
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
  rw [replace, installBank, EnsembleWitness.ofTables_heights, TableWindow.fill,
    List.map_append, List.map_append, List.map_take, List.map_drop]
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
  rw [arrays, List.getElem?_map, List.getElem?_map]
  exact congrArg (Option.map Table.table)
    ((providerWindow ctx).retained w _ (by exact providers_components ctx w typed) outside)

private theorem table_ledgers (ch : RawChannel SP1Field) :
    (replace ctx w typed).tables.map (·.interactionsWith ch) =
      ((providerWindow ctx).fill w (providers ctx w typed)).map (·.interactionsWith ch) := by
  rw [replace, installBank, EnsembleWitness.ofTables_tables, withDerivedData_tableLedgers]

/-- A nonprovider table retains its full ordered ledger on every channel at its original slot. -/
theorem slot_ledger (i : ℕ) (outside : i < 32 ∨ 55 ≤ i) (ch : RawChannel SP1Field) :
    ((replace ctx w typed).tables[i]?).map (·.interactionsWith ch) =
      (w.tables[i]?).map (·.interactionsWith ch) := by
  rw [← List.getElem?_map, table_ledgers, List.getElem?_map,
    (providerWindow ctx).retained w _ (by exact providers_components ctx w typed) outside]

/-- A typed client slot keeps every occurrence under the regenerated prover data. -/
theorem table_ledger {component : Component SP1Field} (slot : TableSlot (withCumulativeResources ctx).tables component)
    (outside : slot.index.val < 32 ∨ 55 ≤ slot.index.val) (ch : RawChannel SP1Field) :
    (slot.table (replace ctx w typed)).interactionsWith ch = (slot.table w).interactionsWith ch := by
  have same := slot_ledger ctx w typed slot.index.val outside ch
  rw [slot.table_lookup, slot.table_lookup, Option.map_some, Option.map_some] at same
  exact Option.some.inj same

/-- Every suffix after the provider bank preserves its complete per-table ledgers. -/
theorem drop_ledgers (start : ℕ) (later : 55 ≤ start) (ch : RawChannel SP1Field) :
    ((replace ctx w typed).tables.drop start).map (·.interactionsWith ch) =
      (w.tables.drop start).map (·.interactionsWith ch) := by
  rw [List.map_drop, List.map_drop]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_map, List.getElem?_map]
  exact slot_ledger ctx w typed _ (Or.inr (by omega)) ch

/-- Rebuilding the providers leaves the complete demand unchanged. Even at the new
canonical environment, the public verifier and every original client issue the same reads. -/
theorem readers_replace : readers ctx (replace ctx w typed) = readers ctx w := by
  let new := replace ctx w typed
  have first : (new.tables.take 32).map (·.interactionsWith byteChannel.toRaw) = (w.tables.take 32).map (·.interactionsWith byteChannel.toRaw) := by
    rw [List.map_take, table_ledgers, ← List.map_take]
    exact congrArg (List.map fun t : Table SP1Field => t.interactionsWith byteChannel.toRaw) ((providerWindow ctx).take_fill w _)
  have verifier : new.verifierInteractionsWith byteChannel.toRaw = w.verifierInteractionsWith byteChannel.toRaw := by
    apply Operations.interactionValuesWith_congr
    rfl
  change new.verifierInteractionsWith byteChannel.toRaw ++ _ = w.verifierInteractionsWith byteChannel.toRaw ++ _
  rw [verifier]
  apply congrArg (List.append _)
  change ((new.tables.take 32 ++ new.tables.drop 55).map (·.interactionsWith byteChannel.toRaw)).flatten =
    ((w.tables.take 32 ++ w.tables.drop 55).map (·.interactionsWith byteChannel.toRaw)).flatten
  have later := drop_ledgers ctx w typed 55 le_rfl byteChannel.toRaw
  rw [List.map_append, List.map_append, first, later]

private theorem filled_ledger (ch : RawChannel SP1Field) :
    (replace ctx w typed).interactionsWith ch = w.verifierInteractionsWith ch ++
      ((providerWindow ctx).fill w (providers ctx w typed)).flatMap (·.interactionsWith ch) := by
  unfold replace installBank
  exact w.ofTables_ledger (withCumulativeResources ctx) _ _ rfl ch

/-- The literal complete ledger after insertion of the regenerated window, for any channel. -/
theorem ledger (ch : RawChannel SP1Field) : (replace ctx w typed).interactionsWith ch =
    w.verifierInteractionsWith ch ++ ((w.tables.take 32).flatMap (·.interactionsWith ch) ++
      ((providers ctx w typed).flatMap (·.interactionsWith ch) ++ (w.tables.drop 55).flatMap (·.interactionsWith ch))) := by
  have result := filled_ledger ctx w typed ch
  rw [TableWindow.fill, List.flatMap_append, List.flatMap_append] at result
  exact result

/-- Rebuilding the Byte providers preserves the entire ordered raw ledger on every other channel. -/
theorem other_ledger (ch : RawChannel SP1Field) (other : ch ≠ byteChannel.toRaw) :
    (replace ctx w typed).interactionsWith ch = w.interactionsWith ch := by
  have quiet (ts : List (Table SP1Field)) (reg : ts.map Table.component = (sp1ProviderTables (p := SP1Prime)).take 23) :
      ts.flatMap (·.interactionsWith ch) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro t seen
    exact t.interactionsWith_nil_of_channel_not_mem
      (NativeCore.byteProvider_channel_silent _ (reg ▸ List.mem_map_of_mem (f := Table.component) seen) ch other)
  have old := quiet _ ((providerWindow ctx).original w)
  have new := quiet _ (by exact providers_components ctx w typed)
  change _ = w.verifierInteractionsWith ch ++ w.tables.flatMap _
  rw [filled_ledger, (providerWindow ctx).ledger_of_eq w _ ch (old.trans new.symm)]

private theorem reorder : ((replace ctx w typed).interactionsWith byteChannel.toRaw).Perm
    (readers ctx w ++ (providers ctx w typed).flatMap (·.interactionsWith byteChannel.toRaw)) := by
  rw [ledger]
  unfold readers
  simp only [List.flatMap_append,List.append_assoc]
  exact ((List.perm_append_comm ..).append_left _).append_left _

/-- The tally funds the actual signed Byte ledger, including arbitrary multiplicities and padding. -/
theorem balanced : LogUpBalanced ((replace ctx w typed).interactionsWith byteChannel.toRaw) := by
  have paid := funded_readers w.data (readers ctx w) (on_byte ctx w)
    (fun i h => (typed i h).1) (fun i h => (typed i h).2)
  intro msg
  exact (balanceOf_perm (reorder ctx w typed)).trans (paid.1 msg)

/-- The exact unweighted occurrence count includes one independently padded height per provider. -/
theorem length_eq : ((replace ctx w typed).interactionsWith byteChannel.toRaw).length = (readers ctx w).length +
    (all.map fun id => WitnessGeneration.demandHeight (keys (requested (readers ctx w)) id).length).sum :=
  (reorder ctx w typed).length_eq.trans ((funded_readers w.data _ (on_byte ctx w)
    (fun i h => (typed i h).1) (fun i h => (typed i h).2)).2)

/-- The full provider bank contributes at most 459007 rows to the actual Byte ledger. -/
theorem length_le : ((replace ctx w typed).interactionsWith byteChannel.toRaw).length ≤ (readers ctx w).length + 459007 := by
  rw [(reorder ctx w typed).length_eq,List.length_append]
  exact Nat.add_le_add_left (supply_height_le ..) _

/-- Every retained and regenerated row satisfies its local constraints in the common final environment. -/
theorem constraints (prior : w.Constraints) : (replace ctx w typed).Constraints := by
  unfold replace installBank
  apply EnsembleWitness.ofTables_constraints
  · rw [withCumulativeResources]
    have eventFree : LookupFree (withEventCounter ctx).tables := by
      rw [withEventCounter]
      exact ProgramCounterInstallation.assembly_lookupFree _ _ _ _ (spatial_lookupFree ctx)
    exact ((CumulativeInstallation.retained _ (dispatchSlot ctx)).lookupFree eventFree).append
      (CumulativeInstallation.extra_lookupFree _ #v[ctx.limits.readBytes] (by decide))
  · apply (providerWindow ctx).constraints w (providers ctx w typed) prior
    intro t seen
    obtain ⟨id,_,rfl⟩ := List.mem_map.mp seen
    exact (ByteProviderDemand.table_valid ..).1

end SP1Clean.Export.NativeShard.SpatialReads.ByteFunding
