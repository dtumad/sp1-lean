import SP1Clean.Export.BootRamBalance
import SP1Clean.Export.BootRegisterRelease

/-! # Arithmetic register and RAM balances for the bounded boot language

The joint Clean assertion connects both outgoing snapshot readers to the same
five private providers. Register and RAM counts can be arbitrary field elements.
The native verifier still enforces the field occurrence bound on every channel.
-/

namespace SP1Clean.Export.BootSnapshotRelease
open Circuit Air.Flat Semantics FormalModel Machine BootExecution NativeShard.SpatialReads
private abbrev Fp := ZMod SP1Prime
attribute [local irreducible] Payload.assembly

/-- All five providers, the physical register reader and the eight pulls of each RAM word. -/
abbrev Input (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (registers ram : Nat) :=
  ProvablePair (BootRegisterBalance.Joint c hc r registers) (ProvableVector PrivateRamPort.Port (8*ram))

/-- Both channel assertions read their publisher columns from the same provider assignment. -/
def circuit (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (registers ram : Nat) : FormalAssertion Fp (Input c hc r registers ram) :=
  ((BootRegisterBalance.withProviders c hc r registers).contramap (J := Input c hc r registers ram)
    Prod.fst Prod.fst (fun _ _ => by simp only [circuit_norm])).conjunction
      ((BootRamBalance.circuit r.ports ram).contramap (fun x => (x.1.1.ram.2,x.2)) (fun x => (x.1.1.ram.2,x.2))
        (fun _ x => by obtain ⟨⟨⟨_,_,_⟩,_⟩,_⟩ := x; simp only [circuit_norm]))

/-- Every typed assignment is in the source domain of the arithmetic verifier. -/
theorem assumptions (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (registers ram : Nat) (x : Input c hc r registers ram Fp) :
    (circuit c hc r registers ram).Assumptions x :=
  ⟨⟨BootProviders.assumptions c hc r x.1.1,trivial⟩,trivial⟩

/-- Keep all native balances except the two outgoing snapshot membership channels. -/
def remaining (name : String) : Bool :=
  BootRegisterBalance.remaining name && name != SnapshotMembership.name true true

/-- Read both sets of physical cells at the public allocation, retaining the opening's
original signed ports in the shared RAM provider. -/
def input? {n b k : Nat} (c : BootClaim) (r : BootProviders.RamCapacity) (registers ram : Nat)
    (h : HintOpening n b k) (bank : BootProviders.Bank c r) : Option (Input c (hintCapacity n b k) r registers ram Fp) := do
  let regs ← BootRegisterBalance.joint? c r registers h bank
  let pair ← BootRamBalance.pack? r.ports ram h.ramPorts h.ramReaderCells
  return (regs,pair.2)

private theorem restored_iff {n b k publishers rows : Nat} (c : BootClaim) (h : HintOpening n b k)
    (tables : HostHintQueue.PrivateSource.Providers.Tables) (regs : PrivateRegisterProvider.Rows Fp)
    (good : BootRamLedger.check c.image.memorySnapshot h.endpoint.entries h.ramPorts = true)
    {x} (packed : BootRamBalance.pack? publishers rows h.ramPorts h.ramReaderCells = some x) :
    let ram := BootRamLedger.restore c h.endpoint h.ramPorts good (.empty Fp)
    h.checkRestoredOn c tables regs ram BootRegisterBalance.remaining = true ↔
      h.checkRestoredOn c tables regs ram remaining = true ∧ (BootRamBalance.circuit publishers rows).Spec x := by
  intro ram
  let ctx := context c (h.suffix c) (h.endpoint.snapshot c)
  let ch := SnapshotMembership.channel ctx true true
  let t := TraceGen.MixedTargetMemory.targetMembers ctx.target.sail.memorySnapshot true
  unfold HintOpening.checkRestoredOn HintOpening.checkRestoredWith
  cases built : h.restoredRows? c tables regs ram with
  | none => simp
  | some w =>
    simp only [Option.any_some,Bool.and_eq_true]
    obtain ⟨bank,client⟩ := h.restored_ram_cells c tables regs ram built
    let provider := targetMemorySlot ctx true
    have same := Table.interactionsWith_eq_of_rows (provider.table w) ram ch bank
      (by rw [provider.table_component]; rfl)
    have funds (key : Array Fp) := BootRamLedger.restore_balance c h.endpoint h.ramPorts good (.empty Fp) key
    have checked := BootRamBalance.rows_of_publications_iff w h.ramPorts
      (fun key => (congrArg (fun es => balanceOf es key) same).trans (funds key)) (client ▸ packed)
    change (BootRamBalance.circuit publishers rows).Spec x ↔ LogUpBalanced (w.interactionsWith ch) at checked
    have named : ch.name = SnapshotMembership.name true true := SnapshotMembership.channel_name ctx true true
    have active : BootRegisterBalance.remaining ch.name = true := by rw [named]; decide
    rw [checkRowsOn_split _ _ _ w BootRegisterBalance.remaining ch (target_channel_registered ctx true) active,← checked]
    simp only [named,and_assoc]
    rfl

/-- Acceptance binds both arithmetic sets of pulls to the submitted native arrays and
checks the residual tables and channels on that same assignment. -/
def Accepts {n b k : Nat} (c : BootClaim) (r : BootProviders.RamCapacity) (registers rows : Nat)
    (h : HintOpening n b k) (bank : BootProviders.Bank c r) : Prop :=
  ∃ x, input? c r registers rows h bank = some x ∧
    (circuit c (hintCapacity n b k) r registers rows).Spec x ∧ BootProviders.AcceptsOn c r h bank remaining

/-- Replacing the native RAM check by the arithmetic check has exactly one additional
fit condition on the number of physical RAM reader rows. -/
theorem accepts_iff {n b k : Nat} (c : BootClaim) (r : BootProviders.RamCapacity) (registers rows : Nat)
    (h : HintOpening n b k) (bank : BootProviders.Bank c r) :
    Accepts c r registers rows h bank ↔ BootRegisterBalance.Accepts c r registers h bank ∧ h.ramReaderCells.length ≤ rows := by
  let provider := BootProviders.input c r h bank
  constructor
  · rintro ⟨x,made,joint,fit,slots,opened,fields,ok,residual⟩
    unfold input? at made
    obtain ⟨regs,built,next⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨ram,packed,out⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj out
    rw [BootRegisterBalance.joint?,Option.map_eq_some_iff] at built
    obtain ⟨readers,regPacked,rfl⟩ := built
    obtain ⟨_,room⟩ := (BootRamBalance.pack?_isSome ..).mp (Option.isSome_iff_exists.mpr ⟨_,packed⟩)
    have shape : ram.1 = provider.ram.2 := by
      unfold BootRamBalance.pack? at packed
      rw [ite_eq_left ⟨fit,room⟩] at packed
      exact congrArg Prod.fst (Option.some.inj packed).symm
    have balanced := joint.2
    change (BootRamBalance.circuit r.ports rows).Spec (provider.ram.2,ram.2) at balanced
    rw [← shape] at balanced
    have good := BootProviders.ram_checked c r h bank fit opened fields ok
    exact ⟨⟨readers,regPacked,joint.1,fit,slots,opened,fields,ok,
      (restored_iff c h _ _ good packed).mpr ⟨residual,balanced⟩⟩,room⟩
  · rintro ⟨⟨regs,built,joint,fit,slots,opened,fields,ok,full⟩,room⟩
    let reads := BootRamLedger.pack (8*rows) (BootRamBalance.reads h.ramReaderCells)
    have packed : BootRamBalance.pack? r.ports rows h.ramPorts h.ramReaderCells = some (provider.ram.2,reads) :=
      ite_eq_left ⟨fit,room⟩
    have good := BootProviders.ram_checked c r h bank fit opened fields ok
    obtain ⟨residual,balanced⟩ := (restored_iff c h _ _ good packed).mp full
    refine ⟨((provider,regs),reads),?_,⟨joint,balanced⟩,fit,slots,opened,fields,ok,residual⟩
    simp only [input?,BootRegisterBalance.joint?,built,Option.map_some,packed]
    rfl

/-- The release compiler constructs an accepting assignment at public reader capacities. -/
theorem compile_checked {c : BootClaim} {hs : List Bytes} {x : BootProviders.Submission c c.limits.liveHints
    c.limits.liveHintBytes (BootProviders.releaseHintWords c) (BootProviders.releaseCapacity c)}
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (built : BootProviders.compile? c c.limits.liveHints c.limits.liveHintBytes
      (BootProviders.releaseHintWords c) (BootProviders.releaseCapacity c) hs = some x) :
    Accepts c (BootProviders.releaseCapacity c) 32 (targetReaderCapacity c.limits true) x.opening x.bank :=
  (accepts_iff ..).mpr ⟨BootRegisterBalance.compile_checked preset built,BootProviders.compiled_reader_fits preset built true⟩

/-- Arithmetic register and RAM balances together with the other native checks accept
exactly the bounded boot executions in the Sail/PolyFun semantics. -/
theorem boot_language_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ x : BootProviders.Submission c c.limits.liveHints c.limits.liveHintBytes
      (BootProviders.releaseHintWords c) (BootProviders.releaseCapacity c),
      Accepts c (BootProviders.releaseCapacity c) 32 (targetReaderCapacity c.limits true) x.opening x.bank := by
  constructor
  · rintro ⟨hs,run⟩
    obtain ⟨x,built⟩ := Option.isSome_iff_exists.mp ((BootProviders.compile_release_iff c preset hs).mpr run)
    exact ⟨x,compile_checked preset built⟩
  · rintro ⟨x,ok⟩
    exact (BootRegisterBalance.boot_language_iff c preset).mpr ⟨x,((accepts_iff ..).mp ok).1⟩

/-- The native residual for an individual arithmetic assignment. The private opening
must reproduce every field from the same hint, register and RAM readers. -/
def Opens (c : BootClaim) {n b k : Nat} (r : BootProviders.RamCapacity) (registers rows : Nat)
    (value : Input c (hintCapacity n b k) r registers rows Fp) : Prop :=
  ∃ x : BootProviders.Submission c n b k r, input? c r registers rows x.opening x.bank = some value ∧
    BootProviders.AcceptsOn c r x.opening x.bank remaining

private theorem opens_iff (c : BootClaim) (n b k : Nat) (r : BootProviders.RamCapacity) (registers rows : Nat) :
    (∃ x : BootProviders.Submission c n b k r, Accepts c r registers rows x.opening x.bank) ↔
      ∃ value, Opens c (n := n) (b := b) (k := k) r registers rows value ∧
        (circuit c (hintCapacity n b k) r registers rows).Spec value := by
  unfold Accepts Opens
  constructor
  · rintro ⟨x,value,made,checked,other⟩
    exact ⟨value,⟨x,made,other⟩,checked⟩
  · rintro ⟨value,⟨x,made,other⟩,checked⟩
    exact ⟨x,value,made,checked,other⟩

/-- The bounded boot language as a predicate on a single typed Clean input. This is the
form accepted by a backend that also recovers the private input for a residual check. -/
theorem assignment_language_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    let r := BootProviders.releaseCapacity c
    let rows := targetReaderCapacity c.limits true
    let hc := hintCapacity c.limits.liveHints c.limits.liveHintBytes (BootProviders.releaseHintWords c)
    c.Language ↔ ∃ value, Opens c (n := c.limits.liveHints) (b := c.limits.liveHintBytes)
      (k := BootProviders.releaseHintWords c) r 32 rows value ∧ (circuit c hc r 32 rows).Spec value := by
  dsimp only
  rw [boot_language_iff c preset]
  exact opens_iff c c.limits.liveHints c.limits.liveHintBytes (BootProviders.releaseHintWords c)
    (BootProviders.releaseCapacity c) 32 (targetReaderCapacity c.limits true)

end SP1Clean.Export.BootSnapshotRelease
