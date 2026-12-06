import SP1Clean.Export.BootHintOpening

/-! # A public arithmetic setup for the boot hint and RAM providers

One Clean assertion checks three incoming hint channels and the outgoing RAM channel.
The boot opening's signed RAM list occupies a public number of ports, independent of the
installed table height. An accepted assignment feeds the same native residual row check
as the data-only decoder. Only the public boot image, FIFO prefix and capacities enter setup.
-/

namespace SP1Clean.Export.BootProviders
open Circuit Air.Flat Semantics FormalModel BootExecution HostHintQueue.PrivateSource
private abbrev Fp := ZMod SP1Prime

/-- Public allocations for changed words, distinct funded intervals and signed RAM ports. -/
structure RamCapacity where
  /-- Maximum number of changed register or RAM words. -/
  words : Nat
  /-- Number of distinct eligible intervals that can be authenticated. -/
  intervals : Nat
  /-- Number of signed occurrences on the target RAM channel. -/
  ports : Nat
deriving Repr, DecidableEq

/-- Shared source FIFO, signed hint channels, and the privately opened, signed RAM ledger. -/
abbrev Input (c : BootClaim) (hc : Providers.Capacity) (r : RamCapacity) :=
  ProvablePair (Providers.Opening hc)
    (PrivateRamPublications.Input c.image.memorySnapshot r.words r.intervals r.ports)

/-- Both checks use the same assignment and public setup on every guest path. -/
def circuit (c : BootClaim) (hc : Providers.Capacity) (r : RamCapacity) :
    FormalAssertion Fp (Input c hc r) :=
  ((Providers.bootCircuit hc c.publicInputs.hints).contramap (J := Input c hc r) Prod.fst Prod.fst
    (fun _ _ => by simp only [circuit_norm])).conjunction
    ((PrivateRamPublications.circuit c.image.memorySnapshot r.words r.intervals r.ports).contramap
      (J := Input c hc r) Prod.snd Prod.snd (fun _ _ => by simp only [circuit_norm]))

theorem assumptions (c : BootClaim) (hc : Providers.Capacity) (r : RamCapacity) (x : Input c hc r Fp) :
    (circuit c hc r).Assumptions x :=
  ⟨Providers.bootCircuit_assumptions x.1 c.publicInputs.hints, PrivateRamPublications.assumptions _ x.2⟩

variable {n b k : Nat}

/-- Private word/cut inventory and one certificate per distinct interval. -/
abbrev Bank (c : BootClaim) (r : RamCapacity) := PrivateRamBatch.Input c.image.memorySnapshot r.words r.intervals Fp

/-- Use the native opening's exact signed messages, with zero weight in unused public slots. -/
def input (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) (bank : Bank c r) : Input c (hintCapacity n b k) r Fp :=
  (h.source,(bank,BootRamLedger.pack r.ports h.ramPorts))

private theorem ram_iff (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) (fits : h.ramPorts.length ≤ r.ports) {slots}
    (opened : c.image.memorySnapshot.openPatch? (h.endpoint.snapshot c).sail.memorySnapshot r.words = some slots) :
    (∃ bank : Bank c r, bank.1.1 = slots.map FinalMemoryChange.encodeSlot ∧
      (PrivateRamPublications.circuit c.image.memorySnapshot r.words r.intervals r.ports).Spec (input c r h bank).2) ↔
      (PrivateRamPublications.requests (BootRamLedger.pack r.ports h.ramPorts)).length ≤ r.intervals ∧
        BootRamLedger.check c.image.memorySnapshot h.endpoint.entries h.ramPorts = true := by
  have agree := BootRamLedger.circuit_iff (k := r.intervals) c h.endpoint opened (BootRamLedger.pack r.ports h.ramPorts) (.empty Fp)
  rw [BootRamLedger.restore?_isSome,BootRamLedger.check_pack _ _ _ fits] at agree
  exact agree

/-- The remaining native check consumes all four realized providers. The success proofs
come from the arithmetic assertion and the binding of its words to the opened endpoint. -/
def Accepts (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) (bank : Bank c r) : Prop :=
  ∃ (fits : h.ramPorts.length ≤ r.ports) (slots : Vector (Option (MemLoc × BitVec 64)) r.words)
    (opened : c.image.memorySnapshot.openPatch? (h.endpoint.snapshot c).sail.memorySnapshot r.words = some slots)
    (fields : bank.1.1 = slots.map FinalMemoryChange.encodeSlot)
    (ok : (circuit c (hintCapacity n b k) r).Spec (input c r h bank)),
    let funded := ((ram_iff c r h fits opened).mp ⟨bank,fields,ok.2⟩).2
    h.checkRestored c (h.hintTables c ok.1) (BootRamLedger.restore c h.endpoint h.ramPorts funded (.empty Fp)) = true

/-- Exactly the three public RAM allocation tests used by the compiler. -/
def Fits (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) : Prop :=
  h.ramPorts.length ≤ r.ports ∧
    (c.image.memorySnapshot.openPatch? (h.endpoint.snapshot c).sail.memorySnapshot r.words).isSome = true ∧
    (PrivateRamPublications.requests (BootRamLedger.pack r.ports h.ramPorts)).length ≤ r.intervals

/-- Generate the shared RAM certificate for a native boot opening at the public capacities. -/
def populate? (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) : Option (Bank c r) := do
  guard (h.ramPorts.length ≤ r.ports)
  let slots ← c.image.memorySnapshot.openPatch? (h.endpoint.snapshot c).sail.memorySnapshot r.words
  let ps := BootRamLedger.pack r.ports h.ramPorts
  guard ((PrivateRamPublications.requests ps).length ≤ r.intervals)
  return (PrivateRamPublications.populate c.image.memorySnapshot (h.endpoint.snapshot c).sail.memorySnapshot slots ps r.intervals).1

theorem populate?_isSome (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) :
    (populate? c r h).isSome = true ↔ Fits c r h := by
  unfold populate? Fits
  by_cases fits : h.ramPorts.length ≤ r.ports
  · cases c.image.memorySnapshot.openPatch? (h.endpoint.snapshot c).sail.memorySnapshot r.words <;>
      by_cases room : (PrivateRamPublications.requests (BootRamLedger.pack r.ports h.ramPorts)).length ≤ r.intervals <;>
      simp [fits,room]
  · simp [fits]

private theorem check_eq (c : BootClaim) (h : HintOpening n b k)
    (hint : (Providers.bootCircuit (hintCapacity n b k) c.publicInputs.hints).Spec h.source)
    (ram : BootRamLedger.check c.image.memorySnapshot h.endpoint.entries h.ramPorts = true) :
    h.check c = h.checkRestored c (h.hintTables c hint) (BootRamLedger.restore c h.endpoint h.ramPorts ram (.empty Fp)) := by
  simp only [HintOpening.check,dite_eq_left hint,BootRamLedger.restore?,dite_eq_left ram,Option.any_some]

/-- Every passing joint submission gives the original whole-boot verdict and fits every capacity. -/
theorem sound (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) {bank} (accepted : Accepts c r h bank) :
    h.check c = true ∧ Fits c r h := by
  obtain ⟨fits,slots,opened,fields,ok,remaining⟩ := accepted
  obtain ⟨room,ram⟩ := (ram_iff c r h fits opened).mp ⟨bank,fields,ok.2⟩
  exact ⟨(check_eq c h ok.1 ram).trans remaining,fits,Option.isSome_iff_exists.mpr ⟨_,opened⟩,room⟩

/-- Compile any accepted native opening that fits. The checked arithmetic witness is
constructed from the submitted endpoint and signed publications. -/
theorem complete (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) (good : h.check c = true) (fit : Fits c r h) :
    ∃ bank, populate? c r h = some bank ∧ Accepts c r h bank := by
  obtain ⟨fits,patch,room⟩ := fit
  obtain ⟨slots,opened⟩ := Option.isSome_iff_exists.mp patch
  let ps := BootRamLedger.pack r.ports h.ramPorts
  let s := c.image.memorySnapshot
  let t := (h.endpoint.snapshot c).sail.memorySnapshot
  let bank := (PrivateRamPublications.populate s t slots ps r.intervals).1
  have checked := good
  unfold HintOpening.check at checked
  split at checked
  next hint =>
    rw [Option.any_eq_true] at checked
    obtain ⟨table,built,_⟩ := checked
    have raw := Option.isSome_iff_exists.mpr ⟨_,built⟩
    rw [BootRamLedger.restore?_isSome] at raw
    have members := (BootRamLedger.check_funded_iff c h.endpoint h.ramPorts fits).mp raw
    have cert := PrivateRamPublications.complete s t opened ps members room
    refine ⟨bank,?_,fits,slots,opened,rfl,⟨hint,cert⟩,?_⟩
    · simp [populate?,fits,opened,ps,room,bank,s,t]
    · exact (check_eq c h hint raw).symm.trans good
  next => exact Bool.noConfusion checked

/-- Exact equivalence for the complete boot submission at these public capacities. -/
theorem language_iff (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) :
    (∃ bank, Accepts c r h bank) ↔ h.check c = true ∧ Fits c r h :=
  ⟨fun ⟨_,ok⟩ => sound c r h ok, fun ⟨ok,fit⟩ => by obtain ⟨bank,_,pass⟩ := complete c r h ok fit; exact ⟨bank,pass⟩⟩

/-- The raw native opening and the arithmetic advice at public capacities. -/
structure Submission (c : BootClaim) (n b k : Nat) (r : RamCapacity) where
  /-- Private endpoint, sparse signed ports and remaining native arrays. -/
  opening : HintOpening n b k
  /-- The RAM interval certificates attached to the same opening. -/
  bank : Bank c r

/-- Run the boot compiler and attach the four-provider assertion at the caller's public allocation. -/
def compile? (c : BootClaim) (n b k : Nat) (r : RamCapacity) (hs : List Bytes) : Option (Submission c n b k r) := do
  let h ← compileHintOpening? c n b k hs
  let bank ← populate? c r h
  return ⟨h,bank⟩

/-- Every successful compilation passes the composed arithmetic and residual native checks. -/
theorem compile?_checked {c : BootClaim} {n b k : Nat} {r : RamCapacity} {hs : List Bytes} {x : Submission c n b k r}
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) (made : compile? c n b k r hs = some x) :
    Accepts c r x.opening x.bank := by
  unfold compile? at made
  obtain ⟨h,raw,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨bank,built,out⟩ := Option.bind_eq_some_iff.mp made
  cases Option.some.inj out
  have fits := (populate?_isSome c r h).mp (Option.isSome_iff_exists.mpr ⟨bank,built⟩)
  obtain ⟨_,other,pass⟩ := complete c r h (compileHintOpening?_checked preset raw) fits
  cases Option.some.inj (built.symm.trans other)
  exact pass

end SP1Clean.Export.BootProviders
