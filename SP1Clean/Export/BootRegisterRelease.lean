import SP1Clean.Export.BootSnapshotCapacity
import SP1Clean.Export.BootRegisterBalance
import SP1Clean.Export.BootProviderCapacity

/-! # Boot acceptance with arithmetic outgoing register balance

The joint Clean assertion handles the register membership channel. Native verification
checks the remaining channels, every field occurrence bound and the submitted physical
rows. The release compiler has a fixed public allocation of 32 reader slots.
-/

namespace SP1Clean.Export.BootRegisterBalance
open Circuit Air.Flat Semantics FormalModel Machine BootExecution NativeShard.SpatialReads
private abbrev Fp := ZMod SP1Prime
attribute [local irreducible] Payload.assembly

/-- Native balances retained after delegating the outgoing register ledger to Clean. -/
def remaining (name : String) : Bool := name != SnapshotMembership.name true false

private theorem restored_iff {n b k m : Nat} (c : BootClaim) (h : HintOpening n b k)
    (tables : HostHintQueue.PrivateSource.Providers.Tables) (ram : Table Fp)
    (x : Input m Fp) (packed : pack? m h.registerReaderCells = some x.2) :
    h.checkRestored c tables x.1 ram = true ↔
      h.checkRestoredOn c tables x.1 ram remaining = true ∧ (circuit m).Spec x := by
  let ctx := context c (h.suffix c) (h.endpoint.snapshot c)
  let ch := SnapshotMembership.channel ctx true false
  unfold HintOpening.checkRestored HintOpening.checkRestoredOn
  cases assembled : h.restoredRows? c tables x.1 ram with
  | none => simp
  | some w =>
    simp only [Option.any_some,Bool.and_eq_true]
    obtain ⟨provider,client⟩ := h.restored_register_cells c tables x.1 ram assembled
    have checked := rows_iff w x provider (client ▸ packed)
    change (circuit m).Spec x ↔ LogUpBalanced (w.interactionsWith ch) at checked
    have split := checkRows_split c (h.suffix c) (h.endpoint.snapshot c) w ch (target_channel_registered ctx false)
    change (_ ∧ checkRows c (h.suffix c) (h.endpoint.snapshot c) w = true) ↔ _
    rw [split,← checked]
    have named : ch.name = SnapshotMembership.name true false := SnapshotMembership.channel_name ctx true false
    simp only [named,and_assoc]
    rfl

/-- At public reader capacity `m`, the shared arithmetic assignment plus native checks
on the other channels verify the submitted opening and bank. -/
def Accepts {n b k : Nat} (c : BootClaim) (r : BootProviders.RamCapacity) (m : Nat)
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
      rw [w.registerReaderCells]
      exact compiled_opening_reader_fits preset made false
    next => contradiction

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
