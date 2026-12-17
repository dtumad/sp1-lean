/-
Authors: Devon Tuma
-/
module

import SP1Clean.Export.BootSlotAllocation
import SP1Clean.Export.BootSlotOriginal
import SP1Clean.Export.BootSlotStreams
public import SP1Clean.Export.BootSlotPayload

/-! # A public physical slot budget for all 130 boot tables

Each registered family supplies both a public formula for its maximum height
and a proof about its own compiled cells. The registry order is checked
against the entire layout, including all provider positions and terminals.
Independent maxima apply to storage. They do not give a bound on a sum of
channel occurrences at simultaneous maximum occupancy.
-/

public section

namespace SP1Clean.Export.BootExecution
open Circuit Air.Flat Semantics Machine FormalModel SlotCapacity
attribute [local irreducible] NativeShard.SpatialReads.Payload.assembly

private def registry : List Rule :=
  [boundary false false,boundary true false,terminal false,
   boundary false true,boundary true true,terminal true,program] ++
  InstructionChipId.all.map (fun id => family (.instruction id)) ++
  (List.finRange 23).map (fun j => family (.byteProvider j)) ++
  [family (.control .memoryBump),family (.control .stateBump),family (.control .haltPadding),family (.control .ecall),
   initial false,initial true,bytePermissions,permissions,publisher .hintRead,family (.control .halt),family (.control .noop)] ++
  (List.finRange 8).map (fun i => host (.bank false (some i))) ++
  (List.finRange 8).map (fun i => host (.bank true (some i))) ++
  [family (.control (.hintLength false)),family (.control (.hintLength true)),hintWords false,hintWords true,
   hint false,hint true,host (.bank false none),host (.bank true none)] ++
  (List.finRange 4).map (fun i => host (.observation i)) ++
  [reader false,reader true,target false,target true,packet 0,packet 1,packet 2,packet 3,packet 4,effect 0,octets,
   stream,publisher .write,effect 1,
   outgoing,queueSeal,blocks,plan,close,effect 2,effect 3,effect 4,effect 5,declarations,packet 5,quiet,eventCounter,charges,totals,suffix,fresh] ++
  (List.finRange 5).map receiver

private theorem ordered : registry.map Rule.position = List.range 130 := by decide +kernel

private theorem count : registry.length = 130 := by
  simpa only [List.length_map,List.length_range] using congrArg List.length ordered

private theorem located {i : Nat} {rule : Rule} (found : registry[i]? = some rule) : rule.position = i := by
  have inside : i < 130 := (List.getElem?_eq_some_iff.mp found).1.trans_eq count
  have same := congrArg (fun xs => xs[i]?) ordered
  rw [List.getElem?_map,found,Option.map_some,List.getElem?_range inside] at same
  exact Option.some.inj same

/-- One public height for each physical table. The index-width cap also applies to
oversized input limits outside the admitted release preset. -/
def releaseSlotBudget (c : BootClaim) : Vector Nat 130 :=
  ⟨(registry.map (fun rule => min UInt64.size (rule.height c))).toArray,by simp only [List.size_toArray,List.length_map,count]⟩

/-- Initial hints charge eight bytes per word. Even the largest release
boundary leaves the padded word provider at most `2^26` slots. -/
theorem releaseSlotBudget_hintWords (c : BootClaim)
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    (releaseSlotBudget c)[87] ≤ 2^26 := by
  have registered : registry[87]? = some (hint true) := by rfl
  have cell : (releaseSlotBudget c).toList[87]? =
      some (min UInt64.size (BootProviders.releaseHintWords c)) := by
    change (registry.map (fun rule => min UInt64.size (rule.height c)))[87]? = _
    rw [List.getElem?_map, registered]
    rfl
  have eq : (releaseSlotBudget c)[87] = min UInt64.size (BootProviders.releaseHintWords c) := by
    simpa using cell
  rw [eq]
  refine (min_le_right _ _).trans ?_
  have bound : c.limits.boundaryBytes ≤ 2^29 + 124 := preset.2.2.2.2.2.2.2.2.2.1
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  omega

/-- The outgoing word walk has the same maximum padded height as the incoming registry. -/
theorem releaseSlotBudget_snapshot (c : BootClaim) : (releaseSlotBudget c)[108] = 2^26 := by
  have registered : registry[108]? = some outgoing := by rfl
  have cell : (releaseSlotBudget c).toList[108]? = some (2^26) := by
    change (registry.map (fun rule => min UInt64.size (rule.height c)))[108]? = _
    rw [List.getElem?_map, registered]
    rfl
  simpa using cell

/-- The block provider has enough room for every stream in the release
preset and its separate four-site compaction ledger fits the field. -/
theorem releaseSlotBudget_blocks (c : BootClaim) : (releaseSlotBudget c)[110] = 2^27 := by
  have registered : registry[110]? = some blocks := by rfl
  have cell : (releaseSlotBudget c).toList[110]? = some (2^27) := by
    change (registry.map (fun rule => min UInt64.size (rule.height c)))[110]? = _
    rw [List.getElem?_map, registered]
    rfl
  simpa using cell

theorem releaseSlotBudget_bounded (c : BootClaim) : ∀ n ∈ (releaseSlotBudget c).toList, n ≤ UInt64.size := by
  intro n member
  simp only [releaseSlotBudget,Vector.toList_mk,List.mem_map] at member
  obtain ⟨_,_,rfl⟩ := member
  exact min_le_left _ _

/-- Every generated native boot trace fits the same public capacities across all
private suffixes and outgoing openings of the claim. -/
theorem compiled_slots_fit {c : BootClaim} {hs : List Bytes} {w : OpenedWitness c}
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) (built : compileOpened? c hs = some w) :
    SlotEnsemble.Fits w.rows (capacities (context c w.hints w.native.target) (releaseSlotBudget c)) := by
  rintro ⟨t,n⟩ member
  obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨row,cap⟩ := List.getElem?_zip_eq_some.mp found
  change w.rows.tables[i]? = some t at row
  change (registry.map (fun rule => min UInt64.size (rule.height c)))[i]? = some n at cap
  rw [List.getElem?_map] at cap
  obtain ⟨rule,atRule,eqn⟩ := Option.map_eq_some_iff.mp cap
  change t.table.length ≤ n
  refine (le_min t.length_le (rule.covers preset built _ ?_)).trans_eq eqn
  rw [located atRule,EnsembleWitness.heights,List.getElem?_map,row]
  rfl

/-- The per-family budget preserves every executing suffix in the original preset. -/
theorem compileSlots?_release_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (hs : List Bytes) : (compileSlots? c (releaseSlotBudget c) hs).isSome = true ↔ c.Executes hs := by
  rw [← compileOpened?_isSome_iff c preset hs]
  cases made : compileOpened? c hs with
  | none => simp [compileSlots?, made]
  | some w =>
    have fit : SlotEnsemble.Fits w.rows (capacities (context c w.hints (w.endpoint.snapshot c)) (releaseSlotBudget c)) :=
      compiled_slots_fit preset made
    simp only [compileSlots?, made, dite_eq_left fit, Option.isSome_some]

/-- One capacity per physical role suffices, with no new private fit hypothesis. -/
theorem language_iff_slots (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ w : SlotWitness c (releaseSlotBudget c), w.Accepted := by
  constructor
  · rintro ⟨hints, run⟩
    obtain ⟨w, made⟩ := Option.isSome_iff_exists.mp ((compileSlots?_release_iff c preset hints).mpr run)
    exact ⟨w, (compileSlots?_accepted made).2⟩
  · rintro ⟨w, valid⟩
    exact ⟨w.hints, w.sound (w.accepted_iff.mp valid).2⟩

end SP1Clean.Export.BootExecution
