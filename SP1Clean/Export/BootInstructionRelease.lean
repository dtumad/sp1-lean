import SP1Clean.Export.BootInstructionCapacity
import SP1Clean.Export.BootReaderRelease

/-! # Ordinary instructions in the bounded boot verifier

The same private assignment contains the provider advice, outgoing readers and 25
ordinary instruction blocks. Each instruction block opens the original submitted cells
at a public height. Its local equations run in Clean while all physical occurrences
remain in the native channel ledgers.
-/

namespace SP1Clean.Export.BootInstructionRelease
open Circuit Air.Flat Semantics FormalModel Machine BootExecution NativeShard.SpatialReads
private abbrev Fp := ZMod SP1Prime
attribute [local irreducible] Payload.assembly

/-- The private provider and reader fields followed by the instruction blocks in registry order. -/
abbrev Input (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (regs rows : Nat) (capacity : InstructionChipId → Nat) :=
  ProvablePair (BootReaderRelease.Input c hc r regs rows)
    (TableRegistry.Input BootInstructionRows.component capacity InstructionChipId.all)

/-- Check the providers, both outgoing readers and every ordinary instruction family. -/
def circuit (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (regs rows : Nat) (capacity : InstructionChipId → Nat) :
    FormalAssertion Fp (Input c hc r regs rows capacity) :=
  ((BootReaderRelease.circuit c hc r regs rows).contramap (J := Input c hc r regs rows capacity)
    Prod.fst Prod.fst (fun _ _ => by simp only [circuit_norm])).conjunction
    ((BootInstructionRows.circuit capacity).contramap Prod.snd Prod.snd (fun _ _ => by simp only [circuit_norm]))

/-- The combined arithmetic verifier accepts arbitrary submitted fields as inputs. -/
theorem assumptions (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (regs rows : Nat) (capacity : InstructionChipId → Nat) (x : Input c hc r regs rows capacity Fp) :
    (circuit c hc r regs rows capacity).Assumptions x :=
  ⟨BootReaderRelease.assumptions c hc r regs rows x.1,TableRegistry.assumptions _ _ _ x.2⟩

private def position (id : InstructionChipId) : Fin 86 :=
  ⟨WriteSourceRegistry.position (.ordinary id),by
    have small : InstructionChipId.all.idxOf id < 25 := List.idxOf_lt_length_iff.mpr (InstructionChipId.mem_all id)
    change 7 + InstructionChipId.all.idxOf id < 86
    omega⟩

variable {n b k : Nat}

/-- Retrieve each whole instruction table from the native submission, including its padding. -/
def cells (h : HintOpening n b k) (id : InstructionChipId) : List (Array Fp) :=
  h.remaining[(position id).val]'(by have := (position id).isLt; omega)

private def pack (capacity : InstructionChipId → Nat) (h : HintOpening n b k) :=
  TableRegistry.pack BootInstructionRows.component capacity InstructionChipId.all (cells h)

private def fits (capacity : InstructionChipId → Nat) (h : HintOpening n b k) : Bool :=
  InstructionChipId.all.all fun id => (cells h id).length ≤ capacity id

private theorem fits_iff (capacity : InstructionChipId → Nat) (h : HintOpening n b k) :
    fits capacity h = true ↔ ∀ id, (cells h id).length ≤ capacity id := by
  simp only [fits,List.all_eq_true,decide_eq_true_eq,InstructionChipId.mem_all,true_implies]

/-- Encode a single native submission at the verifier's capacities. Reject an oversized
family before constructing any truncated block. -/
def input? (c : BootClaim) (r : BootProviders.RamCapacity) (regs rows : Nat)
    (capacity : InstructionChipId → Nat) (s : BootProviders.Submission c n b k r) :
    Option (Input c (hintCapacity n b k) r regs rows capacity Fp) :=
  if fits capacity s.opening then
    (BootReaderRelease.input? c r regs rows s.opening s.bank).map fun y => (y,pack capacity s.opening)
  else none

private def residualRows (c : BootClaim) (h : HintOpening n b k) (ts : HostHintQueue.PrivateSource.Providers.Tables)
    (rs : PrivateRegisterProvider.Rows Fp) (ram : Table Fp) : Bool :=
  h.checkRestoredWith c ts rs ram fun w =>
    let ctx := context c (h.suffix c) (h.endpoint.snapshot c)
    checkRowsSelected c (h.suffix c) (h.endpoint.snapshot c) w (BootInstructionRows.remaining ctx w) BootSnapshotRelease.remaining

private theorem restored_iff (c : BootClaim) (h : HintOpening n b k) (ts : HostHintQueue.PrivateSource.Providers.Tables)
    (rs : PrivateRegisterProvider.Rows Fp) (ram : Table Fp) (capacity : InstructionChipId → Nat) (room : fits capacity h = true) :
    BootReaderRelease.residualRows c h ts rs ram = true ↔ residualRows c h ts rs ram = true ∧
      (BootInstructionRows.circuit capacity).Spec (pack capacity h) := by
  let ctx := context c (h.suffix c) (h.endpoint.snapshot c)
  unfold BootReaderRelease.residualRows residualRows HintOpening.checkRestoredWith
  cases made : h.restoredRows? c ts rs ram with
  | none => simp
  | some w =>
    have original (id) : ((BootInstructionRows.slot ctx id).table w).table = cells h id :=
      h.restored_prefix_cells c ts rs ram made (position id)
    have agree := BootInstructionRows.checkRows_iff c (h.suffix c) (h.endpoint.snapshot c) w capacity
      (fun id => (congrArg List.length (original id)).trans_le ((fits_iff capacity h).mp room id)) BootSnapshotRelease.remaining
    dsimp only at agree
    rw [show (fun id => ((BootInstructionRows.slot ctx id).table w).table) = cells h from funext original] at agree
    simp only [Option.any_some,Bool.and_eq_true,agree]
    exact and_assoc.symm

private theorem native_iff (c : BootClaim) (r : BootProviders.RamCapacity) (s : BootProviders.Submission c n b k r)
    (capacity : InstructionChipId → Nat) (room : fits capacity s.opening = true) :
    BootProviders.AcceptsWith c r s.opening s.bank (BootReaderRelease.residualRows c s.opening) ↔
      BootProviders.AcceptsWith c r s.opening s.bank (residualRows c s.opening) ∧
        (BootInstructionRows.circuit capacity).Spec (pack capacity s.opening) := by
  constructor
  · rintro ⟨fit,slots,opened,fields,ok,full⟩
    obtain ⟨other,checked⟩ := (restored_iff c s.opening _ _ _ capacity room).mp full
    exact ⟨⟨fit,slots,opened,fields,ok,other⟩,checked⟩
  · rintro ⟨⟨fit,slots,opened,fields,ok,other⟩,checked⟩
    exact ⟨fit,slots,opened,fields,ok,(restored_iff c s.opening _ _ _ capacity room).mpr ⟨other,checked⟩⟩

/-- Native opening for one decoded arithmetic assignment. All 98 remaining local
predicates, 68 balances and 70 occurrence bounds apply to the same restored tables. -/
def Opens (c : BootClaim) (r : BootProviders.RamCapacity) (regs rows : Nat) (capacity : InstructionChipId → Nat)
    (x : Input c (hintCapacity n b k) r regs rows capacity Fp) : Prop :=
  ∃ s : BootProviders.Submission c n b k r,
    input? c r regs rows capacity s = some x ∧ BootProviders.AcceptsWith c r s.opening s.bank (residualRows c s.opening)

/-- The original snapshot verification and the new arithmetic opening agree on each
submission whose instruction blocks fit the selected public capacities. -/
theorem accepts_iff (c : BootClaim) (r : BootProviders.RamCapacity) (regs rows : Nat)
    (capacity : InstructionChipId → Nat) (s : BootProviders.Submission c n b k r) :
    (∃ x, input? c r regs rows capacity s = some x ∧ (circuit c (hintCapacity n b k) r regs rows capacity).Spec x ∧
      BootProviders.AcceptsWith c r s.opening s.bank (residualRows c s.opening)) ↔
      BootSnapshotRelease.Accepts c r regs rows s.opening s.bank ∧ ∀ id, (cells s.opening id).length ≤ capacity id := by
  rw [BootReaderRelease.accepts_iff c r regs rows s,← fits_iff]
  unfold input?
  by_cases room : fits capacity s.opening = true
  · simp only [room,ite_true,Option.map_eq_some_iff,and_true]
    constructor
    · rintro ⟨_,⟨y,packed,rfl⟩,⟨reader,ordinary⟩,native⟩
      exact ⟨y,packed,reader,(native_iff c r s capacity room).mpr ⟨native,ordinary⟩⟩
    · rintro ⟨y,packed,reader,native⟩
      obtain ⟨other,ordinary⟩ := (native_iff c r s capacity room).mp native
      exact ⟨_,⟨y,packed,rfl⟩,⟨reader,ordinary⟩,other⟩
  · simp [room]

/-- The public event budget covers each rounded physical instruction bucket. -/
def releaseCapacity (c : BootClaim) (_ : InstructionChipId) : Nat := WitnessGeneration.demandHeight c.limits.events

private theorem compiled_fits {c : BootClaim} {hs : List Bytes} {r : BootProviders.RamCapacity}
    {s : BootProviders.Submission c n b k r} (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (built : BootProviders.compile? c n b k r hs = some s) (id : InstructionChipId) :
    (cells s.opening id).length ≤ releaseCapacity c id := by
  obtain ⟨w,made,opening⟩ := BootProviders.compiled_opening built
  rw [opening]
  have original := w.prefix_cells n b k (position id)
  exact (congrArg List.length original).trans_le (BootInstructionRows.compiled_opening_fits preset made id)

/-- At the release capacities the combined Clean assertion and its native opening
recognize precisely the bounded Sail/PolyFun boot language. -/
theorem assignment_language_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    let r := BootProviders.releaseCapacity c
    let regs := 32
    let rows := targetReaderCapacity c.limits true
    let capacity := releaseCapacity c
    let hc := hintCapacity c.limits.liveHints c.limits.liveHintBytes (BootProviders.releaseHintWords c)
    c.Language ↔ ∃ x, Opens c (n := c.limits.liveHints) (b := c.limits.liveHintBytes)
      (k := BootProviders.releaseHintWords c) r regs rows capacity x ∧ (circuit c hc r regs rows capacity).Spec x := by
  dsimp only
  constructor
  · rintro ⟨hs,run⟩
    obtain ⟨s,built⟩ := Option.isSome_iff_exists.mp ((BootProviders.compile_release_iff c preset hs).mpr run)
    obtain ⟨x,packed,spec,native⟩ := (accepts_iff c _ _ _ _ s).mpr ⟨BootSnapshotRelease.compile_checked preset built,compiled_fits preset built⟩
    exact ⟨x,⟨s,packed,native⟩,spec⟩
  · rintro ⟨x,⟨s,packed,native⟩,spec⟩
    exact (BootSnapshotRelease.boot_language_iff c preset).mpr ⟨s,((accepts_iff c _ _ _ _ s).mp ⟨x,packed,spec,native⟩).1⟩

end SP1Clean.Export.BootInstructionRelease
