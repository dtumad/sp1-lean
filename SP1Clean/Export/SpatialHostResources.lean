module

public import SP1Clean.Export.SpatialHintReadCapacity
import SP1Clean.Proofs.Chips.HostHintReadChip.ResourceCharge

/-! # One spatial accumulator for read bytes and padded guest writes

The event-counted shard contains both charge sources. The original HINT_READ handler at
63 issues its padded word count and the original WRITE dispatcher at 106 issues its byte
length. The same two appended tables receive both kinds and fix one terminal per key.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources
open Circuit Air.Flat Soundness CumulativeBudget Semantics
variable (ctx : InstalledAssembly.Context)

/-- Event-counted spatial assembly on which both producers already reside. -/
abbrev base := withEventCounter ctx
/-- Fresh charge and running-total channel names supplied by the shared accumulator. -/
abbrev names := CumulativeInstallation.names (base ctx)
/-- Event-counted tables with the existing WRITE dispatcher decorated to issue read charges. -/
abbrev readPrefix := CumulativeInstallation.marked (base ctx) (dispatchSlot ctx)

/-- Public ceilings in each accumulator's native unit. -/
@[expose] def limits : Vector ℕ 2 := #v[ctx.limits.readBytes, ctx.limits.writeBytes / 8]

private theorem hint_registered : (base ctx).tables[63]? = some HostHintReadChip.component := by
  let final := ctx.rebasedHintQueue
  rw [event_retains ctx (by decide) (by decide)]
  refine (spatial_component_at ctx (63 : Fin 98) (by decide)).trans ?_
  rw [WriteSourceRegistry.tables_eq,List.getElem?_mapIdx]
  have found := WriteMixedControlTables.registered_at ctx.image ctx.source ctx.target final .hintRead
  change (WriteSourceRegistry.base ctx.image ctx.source ctx.target final).tables[63]? = some HostHintReadChip.component at found
  change ((WriteSourceRegistry.base ctx.image ctx.source ctx.target final).tables[63]?).map _ = _
  rw [found,Option.map_some]
  apply congrArg some
  change WriteSourceRegistry.decorate 63 _ = _
  rw [WriteSourceRegistry.decorate,show WriteSourceRegistry.sourceAt 63 = none by decide]
  rfl

/-- The previous HINT handler occupies the original slot after spatial and event installation. -/
@[expose] def hintSlot : TableSlot (base ctx).tables HostHintReadChip.component := TableSlot.ofGetElem? (hint_registered ctx)

/-- The original HINT_READ handler slot after the dispatcher decoration. -/
@[expose] def prefixHint : TableSlot (readPrefix ctx).tables HostHintReadChip.component :=
  CumulativeInstallation.markedOther (base ctx) (dispatchSlot ctx) (hintSlot ctx) (by change (106 : ℕ) ≠ 63; decide)

private theorem hint_channels (ens : Ensemble SP1Field SP1PublicIO) (slot : TableSlot ens.tables HostHintReadChip.component)
    (charge : (chargeChannel (names ctx)).toRaw ∈ ens.channels) : (HintSource.component (names ctx)).circuit.channels ⊆ ens.channels := by
  intro ch used
  rw [HintSource.channels] at used
  rcases List.mem_append.mp used with prior | new
  · exact ens.tables_channels _ (List.mem_of_getElem? slot.lookup) prior
  · exact List.mem_singleton.mp new ▸ charge

attribute [local irreducible] withEventCounter SpatialReads.assembly NativeShard.assembly

/-- Install the existing guarded source's charge without changing any owned table rows. -/
private def markHint (ens : Ensemble SP1Field SP1PublicIO) (slot : TableSlot ens.tables HostHintReadChip.component)
    (charge : (chargeChannel (names ctx)).toRaw ∈ ens.channels) : Ensemble SP1Field SP1PublicIO :=
  ens.replaceComponent slot (HintSource.component (names ctx)) rfl (hint_channels ctx ens slot charge)

/-- All 121 original tables, with the two source receipts installed in their original places. -/
def sources : Ensemble SP1Field SP1PublicIO := markHint ctx (readPrefix ctx) (prefixHint ctx) (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The public 123-table spatial assembly with both resource ceilings fixed in one terminal registry. -/
def assembly : Ensemble SP1Field SP1PublicIO :=
  let whole := CumulativeInstallation.assembly (base ctx) (dispatchSlot ctx) (limits ctx) (by decide)
  let slot := (prefixHint ctx).appendLeft (CumulativeInstallation.extra (base ctx) (limits ctx) (by decide))
  markHint ctx whole slot (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The public verifier and every original row remain in place as the two counter tables are appended. -/
theorem appended : Ensemble.AppendedTables (sources ctx) (assembly ctx) (CumulativeInstallation.extra (base ctx) (limits ctx) (by decide)) := by
  constructor
  · let prior := (readPrefix ctx).tables
    let extra := CumulativeInstallation.extra (base ctx) (limits ctx) (by decide)
    let i := (prefixHint ctx).index
    let c := HintSource.component (p := SP1Prime) (names ctx)
    change (prior ++ extra).set i.val c = prior.set i.val c ++ extra
    exact List.set_append_left _ _ i.isLt
  · exact (CumulativeInstallation.appended (base ctx) (dispatchSlot ctx) (limits ctx) (by decide)).verifier

theorem table_count : (assembly ctx).tables.length = 123 := by
  change ((CumulativeInstallation.assembly (base ctx) (dispatchSlot ctx) (limits ctx) (by decide)).tables.set _ _).length = 123
  rw [List.length_set,CumulativeInstallation.table_count,withEventCounter_count]

/-- Every slot away from the two publishers survives both charge decorations. -/
@[expose] def retainedSourceSlot {c : Component SP1Field} (old : TableSlot (base ctx).tables c)
    (hint : old.index.val ≠ (hintSlot ctx).index.val) (dispatch : old.index.val ≠ (dispatchSlot ctx).index.val) :
    TableSlot (sources ctx).tables c :=
  let read := CumulativeInstallation.markedOther (base ctx) (dispatchSlot ctx) old dispatch.symm
  read.setOther (prefixHint ctx).index.val (HintSource.component (names ctx)) hint.symm

/-- The two charge publishers are the only replacements in the event-counted registry. -/
theorem retains_event {i : ℕ} (inside : i < 121) (hint : i ≠ 63) (dispatch : i ≠ 106) :
    (assembly ctx).tables[i]? = (withEventCounter ctx).tables[i]? := by
  let old := TableSlot.ofIndex (withEventCounter ctx).tables ⟨i, by rwa [withEventCounter_count]⟩
  exact ((appended ctx).prefixSlot (retainedSourceSlot ctx old hint dispatch)).lookup.trans old.lookup.symm

/-- Original spatial components survive both counter installations off the three publishers. -/
theorem retains_spatial {i : ℕ} (inside : i < 120) (rom : i ≠ 6) (hint : i ≠ 63) (dispatch : i ≠ 106) :
    (assembly ctx).tables[i]? = (SpatialReads.assembly ctx).tables[i]? :=
  (retains_event ctx (by omega) hint dispatch).trans (event_retains ctx inside rom)

/-- Erase the HINT publication in place while preserving every physical constraint and other channel. -/
theorem retained : Ensemble.SameRows (fun ch => ch ≠ (chargeChannel (names ctx)).toRaw) (readPrefix ctx) (sources ctx) := by
  exact Ensemble.SameRows.ofReplacement _ (prefixHint ctx) (HintSource.sameRows (names ctx)).symm
    (hint_channels ctx (readPrefix ctx) (prefixHint ctx) (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Recover the original 121 tables from both clocked source decorations. -/
@[expose] def sourceBase (w : EnsembleWitness (sources ctx)) : EnsembleWitness (base ctx) :=
  (CumulativeInstallation.retained (base ctx) (dispatchSlot ctx)).transport ((retained ctx).transport w)

theorem sourceBase_rows (w : EnsembleWitness (sources ctx)) (i : Fin (base ctx).tables.length) :
    ((sourceBase ctx w).tables[i.val]'(by rw [← EnsembleWitness.same_length]; exact i.isLt)).table =
      (w.tables[i.val]'(by
        rw [← w.same_length]
        exact Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.isLt (CumulativeInstallation.retained (base ctx) (dispatchSlot ctx)).length) (retained ctx).length)).table := by
  let read := CumulativeInstallation.retained (base ctx) (dispatchSlot ctx)
  let j : Fin (readPrefix ctx).tables.length := ⟨i.val,Nat.lt_of_lt_of_eq i.isLt read.length⟩
  exact (read.rows ((retained ctx).transport w) i).trans ((retained ctx).rows w j)

/-- The original event-counted witness consists of the very same source arrays. -/
@[expose] def project (w : EnsembleWitness (assembly ctx)) : EnsembleWitness (base ctx) :=
  sourceBase ctx ((appended ctx).project w)

/-- Every authentic old array survives both source decorations. -/
theorem project_rows (w : EnsembleWitness (assembly ctx)) (i : Fin (base ctx).tables.length) :
    ((project ctx w).tables[i.val]'(by rw [← EnsembleWitness.same_length]; exact i.isLt)).table =
      (w.tables[i.val]'(by rw [← w.same_length,table_count]; exact i.isLt.trans_le ((withEventCounter_count ctx).le.trans (by decide)))).table := by
  let read := CumulativeInstallation.retained (base ctx) (dispatchSlot ctx)
  let pre := (appended ctx).project w
  let old := (retained ctx).transport pre
  let j : Fin (readPrefix ctx).tables.length := ⟨i.val,Nat.lt_of_lt_of_eq i.isLt read.length⟩
  let k : Fin (sources ctx).tables.length := ⟨j.val,Nat.lt_of_lt_of_eq j.isLt (retained ctx).length⟩
  have a := read.rows old i
  have b := (retained ctx).rows pre j
  have d := (appended ctx).rows w k
  exact a.trans (b.trans d)

/-- Earlier ledgers retain their complete ordered lists, including every disabled occurrence. -/
theorem project_ledger (w : EnsembleWitness (assembly ctx)) (ch : RawChannel SP1Field) (old : ch ∈ (base ctx).channels) :
    (project ctx w).interactionsWith ch = w.interactionsWith ch := by
  rw [project,sourceBase,(CumulativeInstallation.retained (base ctx) (dispatchSlot ctx)).ledger _ ch old,
    (retained ctx).ledger _ ch (CumulativeInstallation.old_distinct (base ctx) ch old).1]
  exact ((appended ctx).ledger_of_silent w ch (CumulativeInstallation.suffix_silent (base ctx) ch old)).symm

/-- All 121 original row constraints survive both erasures and the removal of the shared arithmetic. -/
theorem project_constraints (w : EnsembleWitness (assembly ctx)) (checked : w.Constraints) : (project ctx w).Constraints := by
  let read := CumulativeInstallation.retained (base ctx) (dispatchSlot ctx)
  have before : LookupFree (base ctx).tables := by
    unfold base withEventCounter
    exact ProgramCounterInstallation.assembly_lookupFree (SpatialReads.assembly ctx) ctx.image (programSlot ctx) ctx.limits.events (spatial_lookupFree ctx)
  exact read.constraints _ ((retained ctx).constraints _ ((appended ctx).constraints w
    ((retained ctx).lookupFree (read.lookupFree before)) checked))

end SP1Clean.Export.NativeShard.SpatialReads.HostResources
