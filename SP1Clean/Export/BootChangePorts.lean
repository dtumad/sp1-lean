module

public import SP1Clean.Export.BootProviderCapacity

/-! # Final-memory demand at a public word capacity

Every register or RAM edit occupies one tagged unit pull. The pull reads its tag,
address and occupancy from the same opening as the two target providers. Public
capacity fixes the expression list. The native occurrence bound charges the occupied
words and every physical producer, including disabled rows.
-/

public section

namespace SP1Clean.Export.BootChangePorts
open Air.Flat Circuit Semantics FinalMemoryChange FormalModel

variable {n : Nat}

/-- One symbolic pull per word, wired directly to the provider opening. -/
@[expose] def ports (words : Var (Opening n) SP1Field) : List (AbstractInteraction SP1Field) :=
  words.toList.map fun e => (channel.pulledIf e.1.1 e.1.2).toRaw

/-- The port list and its channel widths are fixed before evaluating any cells. -/
theorem layout (words : Var (Opening n) SP1Field) :
    (ports words).length = n ∧ ∀ i ∈ ports words, i.channel = channel.toRaw := by
  refine ⟨by simp [ports], ?_⟩
  intro i mem
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp mem
  rfl

/-- Count occupied demand sites as naturals, without field arithmetic. -/
@[expose] def count (words : Opening n SP1Field) : Nat := words.toList.countP (·.1.1 == 1)

/-- Evaluating the symbolic list reads the same keys and flags as the two providers. -/
theorem eval_ports (words : Var (Opening n) SP1Field) (env : Environment SP1Field) :
    (ports words).map (AbstractInteraction.eval env) =
      (eval env words).toList.map (fun e => channel.pulledIfValue e.1.1 e.1.2) := by
  rw [eval_vector (α := Entry), Vector.toList_map]
  simp only [ports, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro e _
  rw [Channel.eval_pulledIf (channel := channel) (enabled := e.1.1) (msg := e.1.2) (env := env)]
  rcases e with ⟨⟨_, _⟩, _⟩
  simp only [circuit_norm]

private theorem encoded (slots : List (Option (MemLoc × BitVec 64))) :
    let fields := slots.map (encodeSlot (p := SP1Prime))
    let pulls := fields.map (fun e => channel.pulledIfValue e.1.1 e.1.2)
    let active := ((slots.filterMap id).map Prod.fst).map (pullKey (p := SP1Prime))
    fields.countP (·.1.1 == 1) = active.length ∧
      ∀ msg, balanceOf pulls msg = balanceOf active msg := by
  induction slots with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons slot slots ih =>
    dsimp only at ih ⊢
    cases slot with
    | none =>
      simp only [List.map_cons, List.countP_cons, encodeSlot, List.filterMap_cons_none (show id none =
        (none : Option (MemLoc × BitVec 64)) from rfl), balanceOf_cons]
      constructor
      · simp only [ih.1, beq_iff_eq, zero_ne_one, ↓reduceIte, Nat.add_zero]
      · intro msg
        rw [ih.2]
        simp [Channel.pulledIfValue, Interaction.signedMult]
    | some e =>
      simp only [List.map_cons, List.countP_cons, encodeSlot, live, List.filterMap_cons_some
        (show id (some e) = some e from rfl), List.length_cons, balanceOf_cons, ih.1, ih.2,
        beq_self_eq_true, ↓reduceIte]
      exact ⟨trivial, fun _ => rfl⟩

/-- Both observations of the native verifier's ledger are preserved separately.
The native demand is evaluated at its own environment. -/
@[expose] def Matches (s t : MemorySnapshot) (words : Var (Opening n) SP1Field) (env : Environment SP1Field) : Prop :=
  ∀ native : Environment SP1Field,
    let demand := (FinalMemoryChangeBoundary.closed (p := SP1Prime) s t).operations.interactionValuesWith
      channel.toRaw native
    count (eval env words) = demand.length ∧ ∀ msg,
      balanceOf ((ports words).map (AbstractInteraction.eval env)) msg = balanceOf demand msg

private theorem matches_of_keys {s t : MemorySnapshot} {words : Var (Opening n) SP1Field} {env : Environment SP1Field}
    {slots : Vector (Option (MemLoc × BitVec 64)) n}
    (bound : eval env words = slots.map encodeSlot)
    (keys : ((slots.toList.filterMap id).map Prod.fst).Perm (s.changes t)) :
    Matches s t words env := by
  intro native
  have perm := keys.map (pullKey (p := SP1Prime))
  have facts := encoded slots.toList
  simp only [ClosedVerifier.operations, FinalMemoryChangeBoundary.closed,
    FinalMemoryChangeBoundary.circuit, FinalMemoryChangeBoundary.values, ↓reduceIte,
    eval_ports, bound, count, Vector.toList_map]
  rw [List.map_map]
  exact ⟨facts.1.trans perm.length_eq, fun msg => (facts.2 msg).trans (balanceOf_perm perm)⟩

/-- Any minimal opening determines its own target. Its words may appear in any order. -/
theorem matches_of_minimal {s : MemorySnapshot} {words : Var (Opening n) SP1Field} {env : Environment SP1Field}
    {slots : Vector (Option (MemLoc × BitVec 64)) n}
    (bound : eval env words = slots.map encodeSlot)
    (minimal : s.minimalPatch (slots.toList.filterMap id) = true) :
    Matches s (s.applyPatch (slots.toList.filterMap id)) words env :=
  matches_of_keys bound (MemorySnapshot.keys_perm_changes minimal)

/-- Canonical packing preserves the original target even when its sparse byte history
differs from the reconstructed one. -/
theorem matches_of_opened {s t : MemorySnapshot} {words : Var (Opening n) SP1Field} {env : Environment SP1Field}
    {slots : Vector (Option (MemLoc × BitVec 64)) n}
    (opened : s.openPatch? t n = some slots) (bound : eval env words = slots.map encodeSlot) :
    Matches s t words env := by
  apply matches_of_keys bound
  rw [MemorySnapshot.openPatch?_entries opened, MemorySnapshot.patch_keys]

/-- The identical count bound and signed balance apply after adjoining arbitrary
physical producers. Zero-weight and repeated producer rows retain their positions. -/
theorem Matches.ledger_iff {s t : MemorySnapshot} {words : Var (Opening n) SP1Field} {env : Environment SP1Field}
    (h : Matches s t words env) (native : Environment SP1Field) (producers : List (Interaction SP1Field)) :
    let demand := (FinalMemoryChangeBoundary.closed (p := SP1Prime) s t).operations.interactionValuesWith
      channel.toRaw native
    (count (eval env words) + producers.length < SP1Prime ∧
      LogUpBalanced ((ports words).map (AbstractInteraction.eval env) ++ producers)) ↔
    ((demand ++ producers).length < SP1Prime ∧ LogUpBalanced (demand ++ producers)) := by
  intro demand
  obtain ⟨length, totals⟩ := h native
  simp only [LogUpBalanced, balanceOf_append, List.length_append, length, totals, demand]

/-- Both target providers use precisely the opening prepared by the native encoder. -/
theorem slots_of_populated {c : BootClaim} {r : BootProviders.RamCapacity} {b k : Nat}
    {h : BootExecution.HintOpening n b k} {bank : BootProviders.Bank c r}
    (made : BootProviders.populate? c r h = some bank) :
    ∃ slots, c.image.memorySnapshot.openPatch? (h.endpoint.snapshot c).sail.memorySnapshot r.words = some slots ∧
      (BootProviders.input c r h bank).ram.1.1.1 = slots.map encodeSlot := by
  obtain ⟨fits, patched, room⟩ :=
    (BootProviders.populate?_isSome c r h).mp (Option.isSome_iff_exists.mpr ⟨_, made⟩)
  obtain ⟨slots, opened⟩ := Option.isSome_iff_exists.mp patched
  refine ⟨slots, opened, ?_⟩
  change bank.ram.1.1 = _
  simpa [BootProviders.populate?, fits, opened, room, PrivateRamPublications.populate,
    PrivateRamBatch.populate, PrivateRamInterval.populateInventory] using
    congrArg (Option.map (fun x : BootProviders.Bank c r => x.ram.1.1)) made.symm

/-- The existing provider encoder fixes the word cells before any native or arithmetic
acceptance test. Neither a table verdict nor a well-formed witness is required here. -/
theorem populated {c : BootClaim} {r : BootProviders.RamCapacity} {b k : Nat}
    {h : BootExecution.HintOpening n b k} {bank : BootProviders.Bank c r}
    (made : BootProviders.populate? c r h = some bank)
    (words : Var (Opening r.words) SP1Field) (env : Environment SP1Field)
    (read : eval env words = (BootProviders.input c r h bank).ram.1.1.1) :
    Matches c.image.memorySnapshot (h.endpoint.snapshot c).sail.memorySnapshot words env := by
  obtain ⟨_, opened, bound⟩ := slots_of_populated made
  exact matches_of_opened opened (read.trans bound)

end SP1Clean.Export.BootChangePorts
