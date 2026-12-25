module

public import SP1Clean.Export.BootHintOpening

/-! # A public arithmetic setup for the boot hint and final-memory providers

One Clean assertion checks three incoming hint channels and both outgoing register and RAM providers.
The boot opening's signed RAM list occupies a public number of ports, independent of the
installed table height. An accepted assignment feeds the same native residual row check
as the data-only decoder. Only the public boot image, FIFO prefix and capacities enter setup.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.BootProviders
open Circuit Air.Flat Semantics FormalModel BootExecution HostHintQueue.PrivateSource

/-- Public allocations for changed words, distinct funded intervals and signed RAM ports. -/
structure RamCapacity where
  /-- Maximum number of changed register or RAM words. -/
  words : Nat
  /-- Number of distinct eligible intervals that can be authenticated. -/
  intervals : Nat
  /-- Number of signed occurrences on the target RAM channel. -/
  ports : Nat
deriving Repr, DecidableEq

/-- Shared source FIFO, the RAM interval advice, and the 32 physical register rows. -/
structure Input (c : BootClaim) (hc : Providers.Capacity) (r : RamCapacity) (F : Type) where
  /-- FIFO and its three weighted publication channels. -/
  hints : Providers.Opening hc F
  /-- Changed words, interval certificates and signed RAM messages. -/
  ram : PrivateRamPublications.Input c.image.memorySnapshot r.words r.intervals r.ports F
  /-- Final words with their signed counts, in register index order. -/
  registers : PrivateRegisterProvider.Rows F
deriving ProvableStruct

/-- All five providers share one public setup. Register and RAM reads use identical word cells. -/
@[expose] def circuit (c : BootClaim) (hc : Providers.Capacity) (r : RamCapacity) :
    FormalAssertion SP1Field (Input c hc r) :=
  let hints := (Providers.bootCircuit hc c.publicInputs.hints).contramap (J := Input c hc r)
    (fun x => x.hints) (fun x => x.hints) (fun _ x => by cases x; simp only [circuit_norm])
  let ram := (PrivateRamPublications.circuit c.image.memorySnapshot r.words r.intervals r.ports).contramap (J := Input c hc r)
    (fun x => x.ram) (fun x => x.ram) (fun _ x => by cases x; simp only [circuit_norm])
  let regs := (PrivateRegisterProvider.circuit c.image.memorySnapshot r.words).contramap (J := Input c hc r)
    (fun x => (x.ram.1.1.1,x.registers)) (fun x => (x.ram.1.1.1,x.registers)) (fun _ x => by cases x; simp only [circuit_norm])
  (hints.conjunction ram).conjunction regs

theorem assumptions (c : BootClaim) (hc : Providers.Capacity) (r : RamCapacity) (x : Input c hc r SP1Field) :
    (circuit c hc r).Assumptions x :=
  ⟨⟨Providers.bootCircuit_assumptions x.hints c.publicInputs.hints,PrivateRamPublications.assumptions _ x.ram⟩,
    PrivateRegisterProvider.assumptions _ _⟩

variable {n b k : Nat}

/-- RAM certificates and submitted register values for the same private endpoint. -/
structure Bank (c : BootClaim) (r : RamCapacity) where
  /-- Private words, classified byte boundaries and interval certificates. -/
  ram : PrivateRamBatch.Input c.image.memorySnapshot r.words r.intervals SP1Field
  /-- The four submitted word limbs for every physical register index. -/
  registers : ProvableVector Word 32 SP1Field

/-- Attach the native opening's original signed weights to all provider values. -/
@[expose] def input (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) (bank : Bank c r) : Input c (hintCapacity n b k) r SP1Field :=
  ⟨h.source,(bank.ram,BootRamLedger.pack r.ports h.ramPorts),PrivateRegisterProvider.withCounts bank.registers h.registerCounts⟩

private theorem ram_iff (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) (fits : h.ramPorts.length ≤ r.ports) {slots}
    (opened : c.image.memorySnapshot.openPatch? (h.endpoint.snapshot c).sail.memorySnapshot r.words = some slots) :
    (∃ bank : PrivateRamBatch.Input c.image.memorySnapshot r.words r.intervals SP1Field, bank.1.1 = slots.map FinalMemoryChange.encodeSlot ∧
      (PrivateRamPublications.circuit c.image.memorySnapshot r.words r.intervals r.ports).Spec (bank,BootRamLedger.pack r.ports h.ramPorts)) ↔
      (PrivateRamPublications.requests (BootRamLedger.pack r.ports h.ramPorts)).length ≤ r.intervals ∧
        BootRamLedger.check c.image.memorySnapshot h.endpoint.entries h.ramPorts = true := by
  have agree := BootRamLedger.circuit_iff (k := r.intervals) c h.endpoint opened (BootRamLedger.pack r.ports h.ramPorts) (.empty SP1Field)
  rw [BootRamLedger.restore?_isSome,BootRamLedger.check_pack _ _ _ fits] at agree
  exact agree

/-- The public provider assertion authenticates the same signed RAM list that the
native decoder uses to restore table 97. -/
theorem ram_checked (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) (bank : Bank c r)
    (fits : h.ramPorts.length ≤ r.ports) {slots}
    (opened : c.image.memorySnapshot.openPatch? (h.endpoint.snapshot c).sail.memorySnapshot r.words = some slots)
    (fields : bank.ram.1.1 = slots.map FinalMemoryChange.encodeSlot)
    (ok : (circuit c (hintCapacity n b k) r).Spec (input c r h bank)) :
    BootRamLedger.check c.image.memorySnapshot h.endpoint.entries h.ramPorts = true :=
  ((ram_iff c r h fits opened).mp ⟨bank.ram,fields,ok.1.2⟩).2

/-- The remaining native check consumes all five realized providers. The success proofs
come from the arithmetic assertion and the binding of its words to the opened endpoint. -/
@[expose] def AcceptsWith (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) (bank : Bank c r)
    (verify : Providers.Tables → PrivateRegisterProvider.Rows SP1Field → Table SP1Field → Bool) : Prop :=
  ∃ (fits : h.ramPorts.length ≤ r.ports) (slots : Vector (Option (MemLoc × BitVec 64)) r.words)
    (opened : c.image.memorySnapshot.openPatch? (h.endpoint.snapshot c).sail.memorySnapshot r.words = some slots)
    (fields : bank.ram.1.1 = slots.map FinalMemoryChange.encodeSlot)
    (ok : (circuit c (hintCapacity n b k) r).Spec (input c r h bank)),
    let funded := ram_checked c r h bank fits opened fields ok
    verify (h.hintTables c ok.1.1) (input c r h bank).registers (BootRamLedger.restore c h.endpoint h.ramPorts funded (.empty SP1Field)) = true

/-- Restore the same arithmetic providers and run the native verifier on their
original signed weights. The matrix supplies the provider specification. -/
@[expose] def checkWith (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) (bank : Bank c r)
    (ok : (circuit c (hintCapacity n b k) r).Spec (input c r h bank))
    (verify : Providers.Tables → PrivateRegisterProvider.Rows SP1Field → Table SP1Field → Bool) : Bool :=
  if fits : h.ramPorts.length ≤ r.ports then
    match opened : c.image.memorySnapshot.openPatch? (h.endpoint.snapshot c).sail.memorySnapshot r.words with
    | none => false
    | some slots =>
      if fields : bank.ram.1.1 = slots.map FinalMemoryChange.encodeSlot then
        let funded := ram_checked c r h bank fits opened fields ok
        verify (h.hintTables c ok.1.1) (input c r h bank).registers (BootRamLedger.restore c h.endpoint h.ramPorts funded (.empty SP1Field))
      else false
  else false

theorem checkWith_iff (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) (bank : Bank c r)
    (ok : (circuit c (hintCapacity n b k) r).Spec (input c r h bank))
    (verify : Providers.Tables → PrivateRegisterProvider.Rows SP1Field → Table SP1Field → Bool) :
    checkWith c r h bank ok verify = true ↔ AcceptsWith c r h bank verify := by
  constructor
  · intro accepted
    unfold checkWith at accepted
    split at accepted
    · next fits =>
      split at accepted
      · exact Bool.noConfusion accepted
      · next slots opened =>
        split at accepted
        · next fields => exact ⟨fits,slots,opened,fields,ok,accepted⟩
        · exact Bool.noConfusion accepted
    · exact Bool.noConfusion accepted
  · rintro ⟨fit,slots,opened,fields,_,yes⟩
    unfold checkWith
    rw [dite_eq_left fit]
    split
    · next absent => cases absent.symm.trans opened
    · next slots' hit =>
      obtain rfl := Option.some.inj (hit.symm.trans opened)
      rw [dite_eq_left fields]
      exact yes

/-- Restore the providers and check all physical rows and the selected channel balances. -/
@[expose] def AcceptsOn (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) (bank : Bank c r)
    (selected : String → Bool) : Prop :=
  AcceptsWith c r h bank (fun t rs ram => h.checkRestoredOn c t rs ram selected)

/-- Five arithmetic providers with all native channel checks enabled. -/
@[expose] def Accepts (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) (bank : Bank c r) : Prop :=
  AcceptsOn c r h bank (fun _ => true)

/-- Exactly the three public RAM allocation tests used by the compiler. -/
@[expose] def Fits (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) : Prop :=
  h.ramPorts.length ≤ r.ports ∧
    (c.image.memorySnapshot.openPatch? (h.endpoint.snapshot c).sail.memorySnapshot r.words).isSome = true ∧
    (PrivateRamPublications.requests (BootRamLedger.pack r.ports h.ramPorts)).length ≤ r.intervals

/-- Generate the shared RAM certificate for a native boot opening at the public capacities. -/
@[expose] def populate? (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) : Option (Bank c r) := do
  guard (h.ramPorts.length ≤ r.ports)
  let slots ← c.image.memorySnapshot.openPatch? (h.endpoint.snapshot c).sail.memorySnapshot r.words
  let ps := BootRamLedger.pack r.ports h.ramPorts
  guard ((PrivateRamPublications.requests ps).length ≤ r.intervals)
  let t := (h.endpoint.snapshot c).sail.memorySnapshot
  return ⟨PrivateRamPublications.populate c.image.memorySnapshot t slots ps r.intervals,PrivateRegisterProvider.values t⟩

theorem populate?_isSome (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) :
    (populate? c r h).isSome = true ↔ Fits c r h := by
  unfold populate? Fits
  by_cases fits : h.ramPorts.length ≤ r.ports
  · cases c.image.memorySnapshot.openPatch? (h.endpoint.snapshot c).sail.memorySnapshot r.words <;>
      by_cases room : (PrivateRamPublications.requests (BootRamLedger.pack r.ports h.ramPorts)).length ≤ r.intervals <;>
      simp [fits,room]
  · simp [fits]

/-- Honest advice carries the complete register file of this boot opening. -/
theorem populated_registers {c : BootClaim} {r : RamCapacity} {h : HintOpening n b k} {bank : Bank c r}
    (built : populate? c r h = some bank) :
    bank.registers = PrivateRegisterProvider.values (h.endpoint.snapshot c).sail.memorySnapshot := by
  have ⟨fits,patched,room⟩ := (populate?_isSome c r h).mp (Option.isSome_iff_exists.mpr ⟨_,built⟩)
  obtain ⟨slots,opened⟩ := Option.isSome_iff_exists.mp patched
  simpa [populate?,fits,opened,room] using congrArg (Option.map Bank.registers) built.symm

private theorem check_eq (c : BootClaim) (h : HintOpening n b k)
    (hint : (Providers.bootCircuit (hintCapacity n b k) c.publicInputs.hints).Spec h.source)
    (ram : BootRamLedger.check c.image.memorySnapshot h.endpoint.entries h.ramPorts = true) :
    h.check c = h.checkRestored c (h.hintTables c hint) (h.registerRows c) (BootRamLedger.restore c h.endpoint h.ramPorts ram (.empty SP1Field)) := by
  simp only [HintOpening.check,dite_eq_left hint,BootRamLedger.restore?,dite_eq_left ram,Option.any_some]

/-- Every passing joint submission gives the original whole-boot verdict and fits every capacity. -/
theorem sound (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) {bank} (accepted : Accepts c r h bank) :
    h.check c = true ∧ Fits c r h := by
  obtain ⟨fits,slots,opened,fields,ok,remaining⟩ := accepted
  obtain ⟨room,ram⟩ := (ram_iff c r h fits opened).mp ⟨bank.ram,fields,ok.1.2⟩
  have registers := ok.2
  change (PrivateRegisterProvider.circuit _ _).Spec (bank.ram.1.1,PrivateRegisterProvider.withCounts bank.registers h.registerCounts) at registers
  rw [fields] at registers
  have words := PrivateRegisterProvider.values_eq _ _ opened registers
  have rows : (input c r h bank).registers = h.registerRows c := congrArg (fun ws => PrivateRegisterProvider.withCounts ws h.registerCounts) words
  rw [rows] at remaining
  exact ⟨(check_eq c h ok.1.1 ram).trans remaining,fits,Option.isSome_iff_exists.mpr ⟨_,opened⟩,room⟩

/-- Compile any accepted native opening that fits. The checked arithmetic witness is
constructed from the submitted endpoint and signed publications. -/
theorem complete (c : BootClaim) (r : RamCapacity) (h : HintOpening n b k) (good : h.check c = true) (fit : Fits c r h) :
    ∃ bank, populate? c r h = some bank ∧ Accepts c r h bank := by
  obtain ⟨fits,patch,room⟩ := fit
  obtain ⟨slots,opened⟩ := Option.isSome_iff_exists.mp patch
  let ps := BootRamLedger.pack r.ports h.ramPorts
  let s := c.image.memorySnapshot
  let t := (h.endpoint.snapshot c).sail.memorySnapshot
  let bank : Bank c r := ⟨PrivateRamPublications.populate s t slots ps r.intervals,PrivateRegisterProvider.values t⟩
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
    have fields : bank.ram.1.1 = slots.map FinalMemoryChange.encodeSlot :=
      PrivateRamPublications.populate_slots s t slots ps r.intervals
    have registers := PrivateRegisterProvider.complete s t opened h.registerCounts
    rw [← fields] at registers
    refine ⟨bank,?_,fits,slots,opened,fields,⟨⟨hint,cert⟩,registers⟩,?_⟩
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
  /-- The RAM certificates and register columns attached to the same opening. -/
  bank : Bank c r

/-- Run the boot compiler and attach the five-provider assertion at the caller's public allocation. -/
@[expose] def compile? (c : BootClaim) (n b k : Nat) (r : RamCapacity) (hs : List Bytes) : Option (Submission c n b k r) := do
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
