import SP1Clean.Export.SpatialResidualByteCost
import SP1Clean.Export.SpatialBumpObservationCapacity
import SP1Clean.Proofs.Completeness.MixedCommitDeclarations

/-! # Byte capacity of the residual original tables on the constructed spatial witness

The two commitment banks share one ECALL clock budget. Each selected event occupies
one lane, whose complete padded height contributes to the physical ledger.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WitnessGeneration
open WriteObservationAssembly WriteProbe WriteProbe.AccessInventory
private abbrev F := ZMod SP1Prime
private abbrev byte := (Channels.byteChannel (p := SP1Prime)).toRaw
variable {ctx : InstalledAssembly.Context}

private theorem retained_height {w : EnsembleWitness (withCumulativeResources ctx)}
    {v : EnsembleWitness (OrderedGaps.assembly ctx)} (i : Fin 98)
    (cells : (w.tables.map Table.table)[i.val]? = (v.tables.map Table.table)[i.val]?) {h : ℕ}
    (rows : v.heights[i.val]? = some h) : (originalTable ctx w i).length = h := by
  have eq := congrArg (Option.map List.length) cells
  simp only [List.getElem?_map,Option.map_map] at eq
  have tall : w.heights[i.val]? = v.heights[i.val]? := by
    simpa only [EnsembleWitness.heights,List.getElem?_map,Function.comp_def] using eq
  have found := tall.trans rows
  have inside : i.val < w.tables.length := by rw [← w.same_length,withCumulativeResources_count]; omega
  rw [EnsembleWitness.heights,List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some] at found
  exact Option.some.inj found

/-- All residual client ledgers are identical on the funded witness, including every zero-count occurrence. -/
theorem originalResidualByteSites_after_funding (w : EnsembleWitness (withCumulativeResources ctx))
    (typed : WriteByteConsumers.Reads (ByteFunding.readers ctx w)) :
    originalResidualByteSites ctx (ByteFunding.replace ctx w typed) = originalResidualByteSites ctx w := by
  unfold originalResidualByteSites
  apply congrArg List.sum
  apply List.map_congr_left
  intro i member
  have allOutside : originalResidualSlots.all (fun j => decide (j.val < 32 ∨ 55 ≤ j.val)) = true := by decide +kernel
  have outside := of_decide_eq_true (List.all_eq_true.mp allOutside i member)
  have same := ByteFunding.slot_ledger ctx w typed i.val outside byte
  have inside (v : EnsembleWitness (withCumulativeResources ctx)) : i.val < v.tables.length := by
    rw [← v.same_length,withCumulativeResources_count]; omega
  rw [List.getElem?_eq_getElem (inside _),List.getElem?_eq_getElem (inside w),Option.map_some,Option.map_some] at same
  exact congrArg List.length (Option.some.inj same)

variable {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table F)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

/-- The remaining 43 original clients fit their joint bound at the compiler's actual heights. -/
theorem compiled_residual_byte_sites (block added : List (Table F)) (roles extra) :
    let bounds := preset.trans InstalledAssembly.fixedProviderPreset_le_native
    let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
      ⟨execution.1.1.mono bounds,execution.1.2⟩
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extra
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    originalResidualByteSites ctx full ≤ 71938999 := by
  intro bounds run initial ordered spatial event full
  have transferred (i : Fin 98) : (full.tables.map Table.table)[i.val]? = (ordered.tables.map Table.table)[i.val]? :=
    (cumulative_original_cells ctx event i).trans (event_original_cells ctx ordered block added roles extra i)
  have retained (i : Fin 98) (later : 6 ≤ i.val) (other : SnapshotClients.roleAt i.val = none) :
      (full.tables.map Table.table)[i.val]? = (initial.tables.map Table.table)[i.val]? :=
    (transferred i).trans (OrderedGaps.retained_arrays ctx run.1 routed data hint packets initial i.val later other)
  have reg := OrderedGaps.boundary_heights ctx run.1 routed data hint packets initial false
  have width := (SparseBoundary.terminal_native_heights run.1 routed
    (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty) data hint).1
  have start := (retained_height 0 (transferred 0) reg.1).le.trans width
  have finish := (retained_height 3 (transferred 3) reg.2.1).le.trans width
  have seals : ordered.heights[2]? = some 1 ∧ ordered.heights[5]? = some 1 := by
    unfold ordered OrderedGaps.withSnapshots
    rw [OrderedGaps.install_heights]
    exact ⟨rfl,rfl⟩
  have incoming := retained_height 2 (transferred 2) seals.1
  have outgoing := retained_height 5 (transferred 5) seals.2
  have pad := (retained 57 (by decide) (by decide)).trans
    (funded_control_cells (ctx := ctx) execution bounds routed data hint packets prepared .haltPadding)
  have halt := (retained 64 (by decide) (by decide)).trans
    (funded_control_cells (ctx := ctx) execution bounds routed data hint packets prepared .halt)
  have paddingHeight : (originalTable ctx full 57).length ≤ 1 := by
    rw [(original_height_of_cells pad).trans (WriteMixedControlTables.heights run routed data).2]
    split <;> decide
  have haltHeight : (originalTable ctx full 64).length ≤ 1 :=
    (original_height_of_cells halt).le.trans (ControlHandlers.tables_checked run.1 data).2.2.2.2.2.1
  have bank (d : Bool) : bankHeight ctx full d = CommitBanks.declarationSites (WriteMixedHostTables.bankRows run.1 d) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro slot _
    have later : 6 ≤ (bankIndex d slot).val := by
      change 6 ≤ 63 + ((if d then 11 else 3) + slot.val)
      omega
    have other : SnapshotClients.roleAt (bankIndex d slot).val = none := by
      cases d <;> fin_cases slot <;> decide
    have lane := (retained (bankIndex d slot) later other).trans
      (funded_host_cells (ctx := ctx) execution bounds routed data hint packets prepared (.bank d (some slot)))
    exact (original_height_of_cells lane).trans (WriteMixedHostTables.lane_height run.1 data d slot)
  have bankBound (d : Bool) : bankHeight ctx full d ≤ 2 * (CommitBanks.calls d events).length := by
    rw [bank d,← (CommitBanks.rows_origins (WriteMixedHostTables.bankRows_eq run.1 d)).length_eq]
    exact CommitBanks.declarationSites_le_twice _
  have ticks := run.1.2.2.1 .ticks
  rw [run.1.1.2.resources_ticks] at ticks
  change (events.map ExecutionEvent.duration).sum ≤ 2^24 at ticks
  have counts := (CommitBanks.calls_ticks events).trans ticks
  have observed := (compiled_refresh_observation execution preset routed data hint packets prepared block added roles extra).2.2.2
  change refreshObservationCost full ≤ 71303168 at observed
  rw [originalResidualByteSites_eq]
  dsimp only
  change 5 * (_ + _) + _ + _ + refreshObservationCost full + (8 * _ + _) + 5 * (_ + _) ≤ _
  have primary := bankBound false
  have deferred := bankBound true
  omega

end SP1Clean.Export.NativeShard.SpatialReads
