module

public import SP1Clean.Export.BootProviders
public import SP1Clean.Export.BootSnapshotCapacity
import SP1Clean.Export.FixedRamCapacity
import SP1Clean.Semantics.Memory.ChangeCapacity

/-! # Public provider capacities for the complete bounded boot language

At most 32 GPRs and the union of the two live-byte supports can change a word.
Every live byte of the final memory can introduce at most two interval boundaries.
The public image and release boundary budget therefore bound all three RAM allocations
before the verifier sees the hint suffix or final snapshot.
-/

public section

open Clean

namespace SP1Clean.Export.BootProviders
open Circuit Air.Flat Semantics FormalModel Machine BootExecution

/-- Capacity covering the whole release profile for this public image and boundary budget. -/
@[expose] def releaseCapacity (c : BootClaim) : RamCapacity :=
  let live := c.limits.boundaryBytes - 125
  let slots := 2 ^ Nat.clog 2 (2 * live + 1)
  ⟨32 + (c.image.memorySnapshot.memory.supportBelow (2^48)).card + live,slots,slots⟩

/-- Every accepted boot witness fits the public RAM allocation, independent of its hints. -/
theorem release_fits {c : BootClaim} (w : OpenedWitness c) (checked : w.native.check = true) (n b k : Nat) :
    Fits c (releaseCapacity c) (w.toHintOpening n b k) := by
  let t := w.native.target
  let ram := BootRamPublications.table w.native
  let live := c.limits.boundaryBytes - 125
  have exec := (w.native.execution_of_check checked).1.1.1
  have support := exec.endpoint_support (endpoint := t) (by simp [t])
  change (t.sail.memory.supportBelow (2^48)).card + 125 ≤ c.limits.boundaryBytes at support
  have liveBound : (t.sail.memory.supportBelow (2^48)).card ≤ live := Nat.le_sub_of_add_le support
  have height := ram.fixed_rows_match
  have same : ram.component = (TraceGen.MixedTargetMemory.targetMembers t.sail.memorySnapshot true).component
      (TraceGen.MixedTargetMemory.targetMembers_fit _ true) := (targetMemorySlot (context c w.hints t) true).table_component w.rows
  rw [same] at height
  have size : ram.length = (InitialMemoryLookup.membership (p := SP1Prime) t.sail.memory (2^48) "sp1.native.target_memory").height := height.1
  have rows := t.sail.memory.intervals_length_le (2^48)
  have ports : ram.length ≤ (releaseCapacity c).ports := by
    rw [size,InitialMemoryLookup.membership_height]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    apply Nat.clog_mono_right
    exact rows.trans (by change 2 * _ + 1 ≤ 2 * live + 1; omega)
  refine ⟨?_,?_,PrivateRamPublications.requests_length_le _⟩
  · rw [OpenedWitness.toHintOpening_ramPorts]
    change (StaticTable.fundedMembershipPorts MemoryIntervalRow ram).length ≤ _
    refine (List.length_filter_le ..).trans ?_
    simpa only [StaticTable.membershipPorts,List.length_map] using ports
  · rw [OpenedWitness.toHintOpening_endpoint]
    apply (MemorySnapshot.openPatch?_isSome ..).mpr
    have changes := MemorySnapshot.changes_length_le_support c.image.memorySnapshot t.sail.memorySnapshot
    change _ ≤ 32 + _ + (t.sail.memory.supportBelow (2^48)).card at changes
    exact changes.trans (Nat.add_le_add_left liveBound _)

/-- The public release dimensions for the immutable hint word provider. -/
@[expose] def releaseHintWords (c : BootClaim) := 2 ^ Nat.clog 2 ((c.limits.boundaryBytes - 125) / 8)

/-- Compiling the whole bounded claim with one public provider setup succeeds exactly for
private inputs that execute. All arithmetic certificates come from the compiler. -/
theorem compile_release_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) (hs : List Bytes) :
    (compile? c c.limits.liveHints c.limits.liveHintBytes (releaseHintWords c) (releaseCapacity c) hs).isSome = true ↔ c.Executes hs := by
  rw [← compileOpened?_isSome_iff c preset hs]
  cases made : compileOpened? c hs with
  | none => simp [compile?,compileHintOpening?,made]
  | some w =>
    have checked := (compileOpened?_accepted made).2
    obtain ⟨_,fit⟩ := w.native.hintSource_capacity checked preset
    obtain ⟨x,defined⟩ := Option.isSome_iff_exists.mp fit
    obtain ⟨room,space,_⟩ := (w.native.hintSource?_eq_some_iff x).mp defined
    have hintFit := w.native.hasHintCapacity_iff.mpr ⟨room,space⟩
    let h := w.toHintOpening c.limits.liveHints c.limits.liveHintBytes (releaseHintWords c)
    obtain ⟨bank,built⟩ := Option.isSome_iff_exists.mp ((populate?_isSome c (releaseCapacity c) h).mpr (release_fits w checked ..))
    have hint : compileHintOpening? c c.limits.liveHints c.limits.liveHintBytes (releaseHintWords c) hs = some h := by
      simp [compileHintOpening?,made,releaseHintWords,hintFit,h]
    simp [compile?,hint,built]

/-- At dimensions fixed by the public claim, the five-provider assertion and residual
130-table native checks admit exactly the bounded Sail/PolyFun boot language. -/
theorem boot_language_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ x : Submission c c.limits.liveHints c.limits.liveHintBytes (releaseHintWords c) (releaseCapacity c),
      Accepts c (releaseCapacity c) x.opening x.bank := by
  constructor
  · rintro ⟨hints,run⟩
    obtain ⟨x,made⟩ := Option.isSome_iff_exists.mp ((compile_release_iff c preset hints).mpr run)
    exact ⟨x,compile?_checked preset made⟩
  · rintro ⟨x,passed⟩
    exact ⟨x.opening.suffix c,x.opening.sound c (sound c _ _ passed).1⟩

/-- A successful provider submission retains the exact opening of the compiled physical witness. -/
theorem compiled_opening {c : BootClaim} {n b k : Nat} {r : RamCapacity} {hs : List Bytes}
    {x : Submission c n b k r} (built : compile? c n b k r hs = some x) :
    ∃ w : OpenedWitness c, compileOpened? c hs = some w ∧ x.opening = w.toHintOpening n b k := by
  unfold BootProviders.compile? at built
  obtain ⟨h,opening,next⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj out
  unfold compileHintOpening? at opening
  split at opening
  next => contradiction
  next w made =>
    split at opening
    next =>
      cases Option.some.inj opening
      exact ⟨w,made,rfl⟩
    next => contradiction

/-- Public bounds cover the exact physical reader cells retained by any successful boot compilation. -/
theorem compiled_reader_fits {c : BootClaim} {n b k : Nat} {r : RamCapacity} {hs : List Bytes}
    {x : Submission c n b k r} (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (built : compile? c n b k r hs = some x) (ram : Bool) :
    (if ram then x.opening.ramReaderCells else x.opening.registerReaderCells).length ≤ targetReaderCapacity c.limits ram := by
  obtain ⟨w,made,opening⟩ := compiled_opening built
  rw [opening]
  cases ram
  · rw [ite_eq_right (by decide : ¬ false = true),w.registerReaderCells]
    exact compiled_opening_reader_fits preset made false
  · rw [ite_eq_left rfl,w.ramReaderCells]
    exact compiled_opening_reader_fits preset made true

end SP1Clean.Export.BootProviders
