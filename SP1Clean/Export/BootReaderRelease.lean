import SP1Clean.Export.BootReaderRows

/-! # Boot verification with the outgoing reader constraints in Clean

The private opening binds both physical blocks and their channel projections to one
submission. The remaining native check enforces structural assembly, all occurrence
bounds, and the local predicates of the other tables.
-/

namespace SP1Clean.Export.BootReaderRelease
open Circuit Air.Flat Semantics FormalModel Machine BootExecution NativeShard.SpatialReads
private abbrev Fp := ZMod SP1Prime
attribute [local irreducible] Payload.assembly

/-- Shared provider and channel inputs together with the two physical reader blocks. -/
abbrev Input (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (regs rows : Nat) :=
  ProvablePair (BootSnapshotRelease.Input c hc r regs rows) (BootReaderRows.Input c.image.memorySnapshot regs rows)

/-- One assertion checks the two local predicates and both outgoing ledgers. -/
def circuit (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (regs rows : Nat) : FormalAssertion Fp (Input c hc r regs rows) :=
  ((BootSnapshotRelease.circuit c hc r regs rows).contramap (J := Input c hc r regs rows)
    Prod.fst Prod.fst (fun _ _ => by simp only [circuit_norm])).conjunction
    ((BootReaderRows.circuit c.image.memorySnapshot regs rows).contramap
      Prod.snd Prod.snd (fun _ _ => by simp only [circuit_norm]))

/-- The shared verifier has no precondition on the prover's submitted fields. -/
theorem assumptions (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (regs rows : Nat) (x : Input c hc r regs rows Fp) :
    (circuit c hc r regs rows).Assumptions x :=
  ⟨BootSnapshotRelease.assumptions c hc r regs rows x.1,trivial,trivial⟩

variable {n b k : Nat}

/-- Encode the same submitted reader bytes that the physical assembler installs. -/
def readerInput (c : BootClaim) (regs rows : Nat) (h : HintOpening n b k) : BootReaderRows.Input c.image.memorySnapshot regs rows Fp :=
  BootReaderRows.pack c.image.memorySnapshot regs rows h.registerReaderCells h.ramReaderCells

/-- Encode the channel projections and the two table blocks from one submitted opening. -/
def input? (c : BootClaim) (r : BootProviders.RamCapacity) (regs rows : Nat) (h : HintOpening n b k)
    (bank : BootProviders.Bank c r) : Option (Input c (hintCapacity n b k) r regs rows Fp) :=
  (BootSnapshotRelease.input? c r regs rows h bank).map (fun x => (x,readerInput c regs rows h))

private theorem room_of_input {c : BootClaim} {r : BootProviders.RamCapacity} {regs rows : Nat} {h : HintOpening n b k}
    {bank : BootProviders.Bank c r} {x} (made : BootSnapshotRelease.input? c r regs rows h bank = some x) :
    h.registerReaderCells.length ≤ regs ∧ h.ramReaderCells.length ≤ rows := by
  cases reg : BootRegisterBalance.pack? regs h.registerReaderCells with
  | none => simp [BootSnapshotRelease.input?, BootRegisterBalance.joint?, reg] at made
  | some v =>
    cases ram : BootRamBalance.pack? r.ports rows h.ramPorts h.ramReaderCells with
    | none => simp [BootSnapshotRelease.input?, BootRegisterBalance.joint?, reg, ram] at made
    | some y =>
      exact ⟨(BootRegisterBalance.pack?_isSome ..).mp (reg ▸ rfl),
        ((BootRamBalance.pack?_isSome r.ports rows h.ramPorts h.ramReaderCells).mp (by rw [ram]; rfl)).2⟩

private def residualRows (c : BootClaim) (h : HintOpening n b k)
    (t : HostHintQueue.PrivateSource.Providers.Tables) (rs : PrivateRegisterProvider.Rows Fp) (m : Table Fp) : Bool :=
  h.checkRestoredWith c t rs m fun w =>
    checkRowsSelected c (h.suffix c) (h.endpoint.snapshot c) w BootReaderRows.remaining BootSnapshotRelease.remaining

private theorem restored_iff (c : BootClaim) (h : HintOpening n b k)
    (t : HostHintQueue.PrivateSource.Providers.Tables) (rs : PrivateRegisterProvider.Rows Fp) (m : Table Fp) (regs rows : Nat)
    (regRoom : h.registerReaderCells.length ≤ regs) (ramRoom : h.ramReaderCells.length ≤ rows) :
    h.checkRestoredOn c t rs m BootSnapshotRelease.remaining = true ↔ residualRows c h t rs m = true ∧
      (BootReaderRows.circuit c.image.memorySnapshot regs rows).Spec (readerInput c regs rows h) := by
  let ctx := context c (h.suffix c) (h.endpoint.snapshot c)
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
    rw [split,← checked]
    exact and_assoc.symm

private theorem native_iff (c : BootClaim) (r : BootProviders.RamCapacity) (h : HintOpening n b k)
    (bank : BootProviders.Bank c r) (regs rows : Nat) (regRoom : h.registerReaderCells.length ≤ regs)
    (ramRoom : h.ramReaderCells.length ≤ rows) :
    BootProviders.AcceptsOn c r h bank BootSnapshotRelease.remaining ↔
      BootProviders.AcceptsWith c r h bank (residualRows c h) ∧
      (BootReaderRows.circuit c.image.memorySnapshot regs rows).Spec (readerInput c regs rows h) := by
  constructor
  · rintro ⟨fit,slots,opened,fields,ok,full⟩
    obtain ⟨other,checked⟩ := (restored_iff c h _ _ _ regs rows regRoom ramRoom).mp full
    exact ⟨⟨fit,slots,opened,fields,ok,other⟩,checked⟩
  · rintro ⟨⟨fit,slots,opened,fields,ok,other⟩,checked⟩
    exact ⟨fit,slots,opened,fields,ok,(restored_iff c h _ _ _ regs rows regRoom ramRoom).mpr ⟨other,checked⟩⟩

/-- The physical blocks and the channel projections must decode from the same native
submission. The two reader tables are omitted from the native local-constraint loop. -/
def Opens (c : BootClaim) (r : BootProviders.RamCapacity) (regs rows : Nat)
    (x : Input c (hintCapacity n b k) r regs rows Fp) : Prop :=
  ∃ s : BootProviders.Submission c n b k r,
    input? c r regs rows s.opening s.bank = some x ∧ BootProviders.AcceptsWith c r s.opening s.bank (residualRows c s.opening)

private theorem transfer (c : BootClaim) (n b k : Nat) (r : BootProviders.RamCapacity) (regs rows : Nat) :
    (∃ x, BootSnapshotRelease.Opens c (n := n) (b := b) (k := k) r regs rows x ∧
      (BootSnapshotRelease.circuit c (hintCapacity n b k) r regs rows).Spec x) ↔
    ∃ x, Opens c (n := n) (b := b) (k := k) r regs rows x ∧ (circuit c (hintCapacity n b k) r regs rows).Spec x := by
  constructor
  · rintro ⟨x,⟨s,made,native⟩,spec⟩
    obtain ⟨rf,mf⟩ := room_of_input made
    obtain ⟨other,checked⟩ := (native_iff c r s.opening s.bank regs rows rf mf).mp native
    exact ⟨(x,readerInput c regs rows s.opening),⟨s,by simp only [input?,made,Option.map_some],other⟩,spec,checked⟩
  · rintro ⟨y,⟨s,packed,other⟩,intact⟩
    obtain ⟨x,made,rfl⟩ := Option.map_eq_some_iff.mp packed
    obtain ⟨spec,checked⟩ := intact
    obtain ⟨rf,mf⟩ := room_of_input made
    exact ⟨x,⟨s,made,(native_iff c r s.opening s.bank regs rows rf mf).mpr ⟨other,checked⟩⟩,spec⟩

/-- The full bounded boot language with both physical readers verified by the public
arithmetic circuit at the capacities provided by the release compiler. -/
theorem assignment_language_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    let r := BootProviders.releaseCapacity c
    let rows := targetReaderCapacity c.limits true
    let hc := hintCapacity c.limits.liveHints c.limits.liveHintBytes (BootProviders.releaseHintWords c)
    c.Language ↔ ∃ x, Opens c (n := c.limits.liveHints) (b := c.limits.liveHintBytes)
      (k := BootProviders.releaseHintWords c) r 32 rows x ∧ (circuit c hc r 32 rows).Spec x := by
  dsimp only
  exact (BootSnapshotRelease.assignment_language_iff c preset).trans (transfer c _ _ _ _ _ _)

end SP1Clean.Export.BootReaderRelease
