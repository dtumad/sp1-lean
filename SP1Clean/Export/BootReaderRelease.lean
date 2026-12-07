import SP1Clean.Export.BootReaderWiring
import SP1Clean.Export.BootProviderRows

/-! # Boot verification with the outgoing reader constraints in Clean

The local equations and both channel assertions read directly from the two physical
blocks in the private submission. The remaining native check enforces structural
assembly, all occurrence bounds, and the local predicates of the other tables.
-/

namespace SP1Clean.Export.BootReaderRelease
open Circuit Air.Flat Semantics FormalModel Machine BootExecution NativeShard.SpatialReads
private abbrev Fp := ZMod SP1Prime
attribute [local irreducible] Payload.assembly

/-- The five providers and the physical cells of the two readers. -/
abbrev Input (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (regs rows : Nat) :=
  ProvablePair (BootProviders.Input c hc r) (BootReaderRows.Input regs rows)

private def channelInput {R : Type} [Mul R] (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (regs rows : Nat) (x : Input c hc r regs rows R) :
    BootSnapshotRelease.Input c hc r regs rows R :=
  let pulls := BootReaderWiring.reads regs rows x.2
  ((x.1,pulls.1),pulls.2)

private theorem eval_channelInput (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (regs rows : Nat) (env : Environment Fp) (x : Var (Input c hc r regs rows) Fp) :
    eval env (channelInput c hc r regs rows x) = channelInput c hc r regs rows (eval env x) := by
  obtain ⟨p,b⟩ := x
  have wire := BootReaderWiring.eval_reads regs rows env b
  simp only [channelInput, circuit_norm]
  simp only [circuit_norm] at wire
  exact congrArg (fun pulls => ((ProvableStruct.eval env p,pulls.1),pulls.2)) wire

/-- One assertion checks the two local predicates and both outgoing ledgers. -/
def circuit (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (regs rows : Nat) : FormalAssertion Fp (Input c hc r regs rows) :=
  ((BootSnapshotRelease.circuit c hc r regs rows).contramap (J := Input c hc r regs rows)
    (channelInput c hc r regs rows) (channelInput c hc r regs rows) (eval_channelInput c hc r regs rows)).conjunction
    ((BootReaderRows.circuit c.image.memorySnapshot regs rows).contramap
      Prod.snd Prod.snd (fun _ _ => by simp only [circuit_norm]))

/-- The shared verifier has no precondition on the prover's submitted fields. -/
theorem assumptions (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (regs rows : Nat) (x : Input c hc r regs rows Fp) :
    (circuit c hc r regs rows).Assumptions x :=
  ⟨BootSnapshotRelease.assumptions c hc r regs rows (channelInput c hc r regs rows x),trivial,trivial⟩

variable {n b k : Nat}

/-- Encode the same submitted reader bytes that the physical assembler installs. -/
def readerInput (regs rows : Nat) (h : HintOpening n b k) : BootReaderRows.Input regs rows Fp :=
  BootReaderRows.pack regs rows h.registerReaderCells h.ramReaderCells

private def Fits (r : BootProviders.RamCapacity) (regs rows : Nat) (h : HintOpening n b k) : Prop :=
  h.registerReaderCells.length ≤ regs ∧ h.ramPorts.length ≤ r.ports ∧ h.ramReaderCells.length ≤ rows

private instance (r : BootProviders.RamCapacity) (regs rows : Nat) (h : HintOpening n b k) :
    Decidable (Fits r regs rows h) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Pack the submitted cells once at the verifier's capacities. The circuit extracts its own channel inputs. -/
def input? (c : BootClaim) (r : BootProviders.RamCapacity) (regs rows : Nat) (h : HintOpening n b k)
    (bank : BootProviders.Bank c r) : Option (Input c (hintCapacity n b k) r regs rows Fp) :=
  if Fits r regs rows h then some (BootProviders.input c r h bank,readerInput regs rows h) else none

private theorem channel_input_eq (c : BootClaim) (r : BootProviders.RamCapacity) (regs rows : Nat)
    (h : HintOpening n b k) (bank : BootProviders.Bank c r) :
    BootSnapshotRelease.input? c r regs rows h bank =
      (input? c r regs rows h bank).map (channelInput c (hintCapacity n b k) r regs rows) := by
  by_cases rf : h.registerReaderCells.length ≤ regs
  · obtain ⟨xs,reg⟩ := Option.isSome_iff_exists.mp ((BootRegisterBalance.pack?_isSome ..).mpr rf)
    by_cases rest : h.ramPorts.length ≤ r.ports ∧ h.ramReaderCells.length ≤ rows
    · have reads := BootReaderWiring.reads_pack regs rows h.registerReaderCells h.ramReaderCells reg rest.2
      simp [BootSnapshotRelease.input?, BootRegisterBalance.joint?, reg, BootRamBalance.pack?, rest, input?, Fits, rf,
        channelInput, readerInput, reads]
    · simp [BootSnapshotRelease.input?, BootRegisterBalance.joint?, reg, BootRamBalance.pack?, rest, input?, Fits, rf]
  · have reg : BootRegisterBalance.pack? regs h.registerReaderCells = none := by simp [BootRegisterBalance.pack?,rf]
    simp [BootSnapshotRelease.input?, BootRegisterBalance.joint?, reg, input?, Fits, rf]

/-- Check the native predicates and balances remaining after both readers and all five providers. -/
def residualRows (c : BootClaim) (h : HintOpening n b k)
    (t : HostHintQueue.PrivateSource.Providers.Tables) (rs : PrivateRegisterProvider.Rows Fp) (m : Table Fp) : Bool :=
  h.checkRestoredWith c t rs m fun w =>
    let ctx := context c (h.suffix c) (h.endpoint.snapshot c)
    checkRowsSelected c (h.suffix c) (h.endpoint.snapshot c) w (BootProviderRows.remaining ctx w) BootSnapshotRelease.remaining

private theorem restored_iff (c : BootClaim) (r : BootProviders.RamCapacity) (h : HintOpening n b k)
    (bank : BootProviders.Bank c r) (regs rows : Nat) (regRoom : h.registerReaderCells.length ≤ regs)
    (ramRoom : h.ramReaderCells.length ≤ rows) (fits : h.ramPorts.length ≤ r.ports) {slots}
    (opened : c.image.memorySnapshot.openPatch? (h.endpoint.snapshot c).sail.memorySnapshot r.words = some slots)
    (fields : bank.ram.1.1 = slots.map FinalMemoryChange.encodeSlot)
    (ok : (BootProviders.circuit c (hintCapacity n b k) r).Spec (BootProviders.input c r h bank)) :
    let t := h.hintTables c ok.1.1
    let rs := (BootProviders.input c r h bank).registers
    let m := BootRamLedger.restore c h.endpoint h.ramPorts (BootProviders.ram_checked c r h bank fits opened fields ok) (.empty Fp)
    h.checkRestoredOn c t rs m BootSnapshotRelease.remaining = true ↔ residualRows c h t rs m = true ∧
      (BootReaderRows.circuit c.image.memorySnapshot regs rows).Spec (readerInput regs rows h) := by
  intro t rs m
  let ctx := context c (h.suffix c) (h.endpoint.snapshot c)
  have hints := h.hintTables_checked c ok.1.1
  have ram := BootRamLedger.restore_checked c h.endpoint h.ramPorts (BootProviders.ram_checked c r h bank fits opened fields ok) (.empty Fp)
  unfold HintOpening.checkRestoredOn residualRows HintOpening.checkRestoredWith
  cases made : h.restoredRows? c t rs m with
  | none => simp
  | some w =>
    have rr := (h.restored_register_cells c t rs m made).2
    have mr := (h.restored_ram_cells c t rs m made).2
    have checked := BootReaderRows.witness_iff c.image.memorySnapshot ctx w regs rows
      ((congrArg List.length rr).trans_le regRoom) ((congrArg List.length mr).trans_le ramRoom)
    rw [rr,mr] at checked
    simp only [Option.any_some,Bool.and_eq_true]
    have split := BootReaderRows.checkRows_iff c (h.suffix c) (h.endpoint.snapshot c) w BootSnapshotRelease.remaining
    dsimp only at split
    have providers := BootProviderRows.check_iff c h t rs m made hints.1 hints.2 ram.1 ram.2 BootSnapshotRelease.remaining
    dsimp only at providers
    rw [split,providers,← checked]
    exact and_assoc.symm

private theorem native_iff (c : BootClaim) (r : BootProviders.RamCapacity) (h : HintOpening n b k)
    (bank : BootProviders.Bank c r) (regs rows : Nat) (regRoom : h.registerReaderCells.length ≤ regs)
    (ramRoom : h.ramReaderCells.length ≤ rows) :
    BootProviders.AcceptsOn c r h bank BootSnapshotRelease.remaining ↔
      BootProviders.AcceptsWith c r h bank (residualRows c h) ∧
      (BootReaderRows.circuit c.image.memorySnapshot regs rows).Spec (readerInput regs rows h) := by
  constructor
  · rintro ⟨fit,slots,opened,fields,ok,full⟩
    obtain ⟨other,checked⟩ := (restored_iff c r h bank regs rows regRoom ramRoom fit opened fields ok).mp full
    exact ⟨⟨fit,slots,opened,fields,ok,other⟩,checked⟩
  · rintro ⟨⟨fit,slots,opened,fields,ok,other⟩,checked⟩
    exact ⟨fit,slots,opened,fields,ok,(restored_iff c r h bank regs rows regRoom ramRoom fit opened fields ok).mpr ⟨other,checked⟩⟩

/-- The native opening binds the provider inputs and the two physical blocks to its submission.
All outgoing reader projections are calculated by the circuit. -/
def Opens (c : BootClaim) (r : BootProviders.RamCapacity) (regs rows : Nat)
    (x : Input c (hintCapacity n b k) r regs rows Fp) : Prop :=
  ∃ s : BootProviders.Submission c n b k r,
    input? c r regs rows s.opening s.bank = some x ∧ BootProviders.AcceptsWith c r s.opening s.bank (residualRows c s.opening)

/-- Transfer a particular provider submission from the snapshot verifier to its physical
reader representation. The same submission supplies every field and the residual rows. -/
theorem accepts_iff (c : BootClaim) (r : BootProviders.RamCapacity) (regs rows : Nat)
    (s : BootProviders.Submission c n b k r) :
    BootSnapshotRelease.Accepts c r regs rows s.opening s.bank ↔
      ∃ y, input? c r regs rows s.opening s.bank = some y ∧
        (circuit c (hintCapacity n b k) r regs rows).Spec y ∧ BootProviders.AcceptsWith c r s.opening s.bank (residualRows c s.opening) := by
  constructor
  · rintro ⟨x,made,spec,native⟩
    rw [channel_input_eq, Option.map_eq_some_iff] at made
    obtain ⟨y,packed,rfl⟩ := made
    unfold input? at packed
    split at packed
    · rename_i fits
      cases packed
      obtain ⟨other,checked⟩ := (native_iff c r s.opening s.bank regs rows fits.1 fits.2.2).mp native
      exact ⟨_,by simp [input?,fits],⟨spec,checked⟩,other⟩
    · contradiction
  · rintro ⟨y,packed,⟨spec,checked⟩,other⟩
    have made := channel_input_eq c r regs rows s.opening s.bank
    rw [packed, Option.map_some] at made
    unfold input? at packed
    split at packed
    · rename_i fits
      cases packed
      exact ⟨_,made,spec,(native_iff c r s.opening s.bank regs rows fits.1 fits.2.2).mpr ⟨other,checked⟩⟩
    · contradiction

/-- The full bounded boot language with both physical readers verified by the public
arithmetic circuit at the capacities provided by the release compiler. -/
theorem assignment_language_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    let r := BootProviders.releaseCapacity c
    let rows := targetReaderCapacity c.limits true
    let hc := hintCapacity c.limits.liveHints c.limits.liveHintBytes (BootProviders.releaseHintWords c)
    c.Language ↔ ∃ x, Opens c (n := c.limits.liveHints) (b := c.limits.liveHintBytes)
      (k := BootProviders.releaseHintWords c) r 32 rows x ∧ (circuit c hc r 32 rows).Spec x := by
  dsimp only
  rw [BootSnapshotRelease.boot_language_iff c preset]
  constructor
  · rintro ⟨s,pass⟩
    obtain ⟨x,packed,spec,native⟩ := (accepts_iff c _ _ _ s).mp pass
    exact ⟨x,⟨s,packed,native⟩,spec⟩
  · rintro ⟨x,⟨s,packed,native⟩,spec⟩
    exact ⟨s,(accepts_iff c _ _ _ s).mpr ⟨x,packed,spec,native⟩⟩

end SP1Clean.Export.BootReaderRelease
