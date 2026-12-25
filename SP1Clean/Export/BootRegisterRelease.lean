module

import SP1Clean.Export.BootSnapshotCapacity
public import SP1Clean.Export.BootRegisterBalance
public import SP1Clean.Export.BootProviderCapacity
import SP1Clean.Export.BootSnapshotLedger

/-! # Boot acceptance with arithmetic outgoing register balance

The joint Clean assertion handles the register membership channel. Native verification
checks the remaining channels, every field occurrence bound and the submitted physical
rows. The release compiler has a fixed public allocation of 32 reader slots.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.BootRegisterBalance
open Circuit Air.Flat Semantics FormalModel Machine BootExecution NativeShard.SpatialReads
attribute [local irreducible] Payload.assembly

/-- Native balances retained after delegating the outgoing register ledger to Clean. -/
@[expose] def remaining (name : String) : Bool := name != SnapshotMembership.name true false

private theorem restored_iff {n b k m : Nat} (c : BootClaim) (h : HintOpening n b k)
    (tables : HostHintQueue.PrivateSource.Providers.Tables) (ram : Table SP1Field)
    (x : Input m SP1Field) (packed : pack? m h.registerReaderCells = some x.2) :
    h.checkRestored c tables x.1 ram = true ↔
      h.checkRestoredOn c tables x.1 ram remaining = true ∧ (circuit m).Spec x := by
  let ctx := context c (h.suffix c) (h.endpoint.snapshot c)
  let ch := SnapshotMembership.channel ctx true false
  unfold HintOpening.checkRestored HintOpening.checkRestoredOn HintOpening.checkRestoredWith
  cases assembled : h.restoredRows? c tables x.1 ram with
  | none => simp
  | some w =>
    simp only [Option.any_some,Bool.and_eq_true]
    obtain ⟨provider,client⟩ := h.restored_register_cells c tables x.1 ram assembled
    have checked := rows_iff w x provider (client ▸ packed)
    change (circuit m).Spec x ↔ LogUpBalanced (w.interactionsWith ch) at checked
    have split := checkRowsOn_split c (h.suffix c) (h.endpoint.snapshot c) w (fun _ => true) ch (target_channel_registered ctx false) rfl
    change (_ ∧ checkRowsOn c (h.suffix c) (h.endpoint.snapshot c) w (fun _ => true) = true) ↔ _
    rw [split,← checked]
    have named : ch.name = SnapshotMembership.name true false := SnapshotMembership.channel_name ctx true false
    simp only [named,Bool.true_and,and_assoc]
    rfl

/-- At public reader capacity `m`, the shared arithmetic assignment plus native checks
on the other channels verify the submitted opening and bank. -/
@[expose] def Accepts {n b k : Nat} (c : BootClaim) (r : BootProviders.RamCapacity) (m : Nat)
    (h : HintOpening n b k) (bank : BootProviders.Bank c r) : Prop :=
  ∃ readers, pack? m h.registerReaderCells = some readers ∧
    (withProviders c (hintCapacity n b k) r m).Spec (BootProviders.input c r h bank,readers) ∧
    BootProviders.AcceptsOn c r h bank remaining

/-- On arbitrary submissions the split check has the complete native verdict and explicitly
rejects an undersized reader allocation. All arithmetic fields refer to the decoded rows. -/
theorem accepts_iff {n b k : Nat} (c : BootClaim) (r : BootProviders.RamCapacity) (m : Nat)
    (h : HintOpening n b k) (bank : BootProviders.Bank c r) :
    Accepts c r m h bank ↔ BootProviders.Accepts c r h bank ∧ h.registerReaderCells.length ≤ m := by
  let provider := BootProviders.input c r h bank
  constructor
  · rintro ⟨readers,packed,joint,fit,slots,opened,fields,ok,residual⟩
    refine ⟨⟨fit,slots,opened,fields,ok,?_⟩,(pack?_isSome ..).mp (Option.isSome_iff_exists.mpr ⟨_,packed⟩)⟩
    exact (restored_iff c h _ _ (provider.registers,readers) packed).mpr ⟨residual,joint.2⟩
  · rintro ⟨⟨fit,slots,opened,fields,ok,full⟩,room⟩
    obtain ⟨readers,packed⟩ := Option.isSome_iff_exists.mp ((pack?_isSome ..).mpr room)
    obtain ⟨residual,balanced⟩ := (restored_iff c h _ _ (provider.registers,readers) packed).mp full
    exact ⟨readers,packed,⟨ok,balanced⟩,fit,slots,opened,fields,ok,residual⟩

/-- Every boot compiler output at the release dimensions passes the split verifier. -/
theorem compile_checked {c : BootClaim} {hs : List Bytes} {x : BootProviders.Submission c c.limits.liveHints
    c.limits.liveHintBytes (BootProviders.releaseHintWords c) (BootProviders.releaseCapacity c)}
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (built : BootProviders.compile? c c.limits.liveHints c.limits.liveHintBytes
      (BootProviders.releaseHintWords c) (BootProviders.releaseCapacity c) hs = some x) :
    Accepts c (BootProviders.releaseCapacity c) 32 x.opening x.bank := by
  refine (accepts_iff ..).mpr ⟨BootProviders.compile?_checked preset built,?_⟩
  exact BootProviders.compiled_reader_fits preset built false

/-- The joint Clean circuit at 32 reader slots and the remaining native checks recognize exactly
the bounded Sail/PolyFun boot language. No reader-size premise is needed from the caller. -/
theorem boot_language_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ x : BootProviders.Submission c c.limits.liveHints c.limits.liveHintBytes
      (BootProviders.releaseHintWords c) (BootProviders.releaseCapacity c),
      Accepts c (BootProviders.releaseCapacity c) 32 x.opening x.bank := by
  constructor
  · rintro ⟨hs,run⟩
    obtain ⟨x,built⟩ := Option.isSome_iff_exists.mp ((BootProviders.compile_release_iff c preset hs).mpr run)
    exact ⟨x,compile_checked preset built⟩
  · rintro ⟨x,ok⟩
    exact (BootProviders.boot_language_iff c preset).mpr ⟨x,((accepts_iff ..).mp ok).1⟩

end SP1Clean.Export.BootRegisterBalance
