module

public import SP1Clean.Export.BootTableRows
public import SP1Clean.Export.BootReaderRelease
public import SP1Clean.Export.BootSnapshotCounts

/-! # Physical table rows in the bounded boot verifier

The same private assignment contains the provider advice, outgoing readers and 56
instruction, control and lookup-provider blocks. Each block opens the original submitted cells
at a public height. Its local equations run in Clean while all physical occurrences
remain in the native channel ledgers.
-/

public section

namespace SP1Clean.Export.BootTableRelease
open Circuit Air.Flat Semantics FormalModel Machine BootExecution NativeShard.SpatialReads BootTableRows
attribute [local irreducible] Payload.assembly

/-- The private provider and reader fields followed by the physical blocks in registry order. -/
abbrev Input (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (regs rows : Nat) (capacity : Family → Nat) :=
  ProvablePair (BootReaderRelease.Input c hc r regs rows)
    (TableRegistry.Input BootTableRows.component capacity families)

/-- Check the providers, both outgoing readers and every registered instruction, control and lookup-provider table. -/
@[expose] def circuit (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (regs rows : Nat) (capacity : Family → Nat) :
    FormalAssertion SP1Field (Input c hc r regs rows capacity) :=
  ((BootReaderRelease.circuit c hc r regs rows).contramap (J := Input c hc r regs rows capacity)
    Prod.fst Prod.fst (fun _ _ => by simp only [circuit_norm])).conjunction
    ((TableRegistry.circuit component capacity families).contramap Prod.snd Prod.snd (fun _ _ => by simp only [circuit_norm]))

/-- The combined arithmetic verifier accepts arbitrary submitted fields as inputs. -/
theorem assumptions (c : BootClaim) (hc : HostHintQueue.PrivateSource.Providers.Capacity)
    (r : BootProviders.RamCapacity) (regs rows : Nat) (capacity : Family → Nat) (x : Input c hc r regs rows capacity SP1Field) :
    (circuit c hc r regs rows capacity).Assumptions x :=
  ⟨BootReaderRelease.assumptions c hc r regs rows x.1,TableRegistry.assumptions _ _ _ x.2⟩

variable {n b k : Nat}

/-- Retrieve each whole registered table from the native submission, including its padding. -/
@[expose] def cells (h : HintOpening n b k) (id : Family) : List (Array SP1Field) :=
  h.remaining[(position id).val]'(by have := (position id).isLt; omega)

private def pack (capacity : Family → Nat) (h : HintOpening n b k) :=
  TableRegistry.pack BootTableRows.component capacity families (cells h)

private def fits (capacity : Family → Nat) (h : HintOpening n b k) : Bool :=
  families.all fun id => (cells h id).length ≤ capacity id

private theorem fits_iff (capacity : Family → Nat) (h : HintOpening n b k) :
    fits capacity h = true ↔ ∀ id, (cells h id).length ≤ capacity id := by
  simp only [fits,List.all_eq_true,decide_eq_true_eq,mem_families,true_implies]

/-- Encode a single native submission at the verifier's capacities. Reject an oversized
family before constructing any truncated block. -/
def input? (c : BootClaim) (r : BootProviders.RamCapacity) (regs rows : Nat)
    (capacity : Family → Nat) (s : BootProviders.Submission c n b k r) :
    Option (Input c (hintCapacity n b k) r regs rows capacity SP1Field) :=
  if fits capacity s.opening then
    (BootReaderRelease.input? c r regs rows s.opening s.bank).map fun y => (y,pack capacity s.opening)
  else none

/-- Restore the submitted cells and check the remaining local predicates and channel ledgers. -/
@[expose] def residualRows (c : BootClaim) (h : HintOpening n b k) (ts : HostHintQueue.PrivateSource.Providers.Tables)
    (rs : PrivateRegisterProvider.Rows SP1Field) (ram : Table SP1Field) : Bool :=
  h.checkRestoredWith c ts rs ram fun w =>
    let ctx := context c (h.suffix c) (h.endpoint.snapshot c)
    BootSnapshotRelease.checkRows c (h.suffix c) (h.endpoint.snapshot c) w (BootTableRows.remaining ctx w)

private theorem restored_iff (c : BootClaim) (h : HintOpening n b k) (ts : HostHintQueue.PrivateSource.Providers.Tables)
    (rs : PrivateRegisterProvider.Rows SP1Field) (ram : Table SP1Field) (capacity : Family → Nat) (room : fits capacity h = true) :
    BootReaderRelease.residualRows c h ts rs ram = true ↔ residualRows c h ts rs ram = true ∧
      (TableRegistry.circuit component capacity families).Spec (pack capacity h) := by
  let ctx := context c (h.suffix c) (h.endpoint.snapshot c)
  unfold BootReaderRelease.residualRows residualRows HintOpening.checkRestoredWith
  cases made : h.restoredRows? c ts rs ram with
  | none => simp
  | some w =>
    have original (id) : ((BootTableRows.slot ctx id).table w).table = cells h id :=
      by
        change (w.tables[(slot ctx id).index.val]'_).table = _
        simp only [slot_position]
        exact h.restored_prefix_cells c ts rs ram made (position id)
    have agree := BootTableRows.checkRows_iff c (h.suffix c) (h.endpoint.snapshot c) w capacity
      (fun id => (congrArg List.length (original id)).trans_le ((fits_iff capacity h).mp room id)) BootSnapshotRelease.remaining
    dsimp only at agree
    rw [show (fun id => ((BootTableRows.slot ctx id).table w).table) = cells h from funext original] at agree
    simp only [Option.any_some,BootSnapshotRelease.checkRows_eq,Bool.and_eq_true,agree]
    exact and_assoc.symm

private theorem native_iff (c : BootClaim) (r : BootProviders.RamCapacity) (s : BootProviders.Submission c n b k r)
    (capacity : Family → Nat) (room : fits capacity s.opening = true) :
    BootProviders.AcceptsWith c r s.opening s.bank (BootReaderRelease.residualRows c s.opening) ↔
      BootProviders.AcceptsWith c r s.opening s.bank (residualRows c s.opening) ∧
        (TableRegistry.circuit component capacity families).Spec (pack capacity s.opening) := by
  constructor
  · rintro ⟨fit,slots,opened,fields,ok,full⟩
    obtain ⟨other,checked⟩ := (restored_iff c s.opening _ _ _ capacity room).mp full
    exact ⟨⟨fit,slots,opened,fields,ok,other⟩,checked⟩
  · rintro ⟨⟨fit,slots,opened,fields,ok,other⟩,checked⟩
    exact ⟨fit,slots,opened,fields,ok,(restored_iff c s.opening _ _ _ capacity room).mpr ⟨other,checked⟩⟩

/-- Native opening for one decoded arithmetic assignment. All 67 remaining local
predicates, 68 balances and 70 occurrence bounds apply to the same restored tables. -/
@[expose] def Opens (c : BootClaim) (r : BootProviders.RamCapacity) (regs rows : Nat) (capacity : Family → Nat)
    (x : Input c (hintCapacity n b k) r regs rows capacity SP1Field) : Prop :=
  ∃ s : BootProviders.Submission c n b k r,
    input? c r regs rows capacity s = some x ∧ BootProviders.AcceptsWith c r s.opening s.bank (residualRows c s.opening)

private theorem packed_provider {c : BootClaim} {r : BootProviders.RamCapacity} {regs rows : Nat}
    {capacity : Family → Nat} {s : BootProviders.Submission c n b k r}
    {x : Input c (hintCapacity n b k) r regs rows capacity SP1Field} (packed : input? c r regs rows capacity s = some x)
    (ok : (circuit c (hintCapacity n b k) r regs rows capacity).Spec x) :
    (BootProviders.circuit c (hintCapacity n b k) r).Spec (BootProviders.input c r s.opening s.bank) := by
  unfold input? at packed
  split at packed <;> try contradiction
  obtain ⟨y,reader,rfl⟩ := Option.map_eq_some_iff.mp packed
  unfold BootReaderRelease.input? at reader
  split at reader <;> try contradiction
  cases Option.some.inj reader
  exact ok.1.1.1.1

/-- Compare every decoded arithmetic field with the packed native opening, then
check the remaining physical predicates and complete occurrence lists. -/
@[expose] def checkOpening (c : BootClaim) (r : BootProviders.RamCapacity) (regs rows : Nat) (capacity : Family → Nat)
    (s : BootProviders.Submission c n b k r) (x : Input c (hintCapacity n b k) r regs rows capacity SP1Field)
    (ok : (circuit c (hintCapacity n b k) r regs rows capacity).Spec x) : Bool :=
  letI : DecidableEq (Input c (hintCapacity n b k) r regs rows capacity SP1Field) :=
    fun a b => decidable_of_iff (toElements a = toElements b) ProvableType.toElements_inj_iff
  if packed : input? c r regs rows capacity s = some x then
    BootProviders.checkWith c r s.opening s.bank (packed_provider packed ok) (residualRows c s.opening)
  else false

theorem checkOpening_iff (c : BootClaim) (r : BootProviders.RamCapacity) (regs rows : Nat) (capacity : Family → Nat)
    (s : BootProviders.Submission c n b k r) (x : Input c (hintCapacity n b k) r regs rows capacity SP1Field)
    (ok : (circuit c (hintCapacity n b k) r regs rows capacity).Spec x) :
    checkOpening c r regs rows capacity s x ok = true ↔ input? c r regs rows capacity s = some x ∧
      BootProviders.AcceptsWith c r s.opening s.bank (residualRows c s.opening) := by
  unfold checkOpening
  split
  · next packed => simpa only [packed,true_and] using BootProviders.checkWith_iff c r s.opening s.bank (packed_provider packed ok) _
  · next absent => simp only [absent,false_and,Bool.false_eq_true]

/-- The original snapshot verification and the new arithmetic opening agree on each
submission whose physical tables fit the selected public capacities. -/
theorem accepts_iff (c : BootClaim) (r : BootProviders.RamCapacity) (regs rows : Nat)
    (capacity : Family → Nat) (s : BootProviders.Submission c n b k r) :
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

private theorem compiled_fits {c : BootClaim} {hs : List Bytes} {r : BootProviders.RamCapacity}
    {s : BootProviders.Submission c n b k r} (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (built : BootProviders.compile? c n b k r hs = some s) (id : Family) :
    (cells s.opening id).length ≤ releaseCapacity c id := by
  obtain ⟨w,made,opening⟩ := BootProviders.compiled_opening built
  rw [opening]
  have original := w.prefix_cells n b k (position id)
  have bound := BootTableRows.compiled_opening_fits preset made id
  change (w.rows.tables[(slot _ id).index.val]'_).length ≤ _ at bound
  simp only [slot_position] at bound
  exact (congrArg List.length original).trans_le bound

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

end SP1Clean.Export.BootTableRelease
