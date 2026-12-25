module

public import SP1Clean.Export.BootChangeRows
public import SP1Clean.Export.BootChangeOrder
import SP1Clean.Export.FixedRamCapacity

/-! # Public checks for the provider's final-memory opening

Two Clean assertions and two independently balanced exact channels check the words
already in the target providers. All dimensions depend on the source and public
capacity. Neither the endpoint nor a separate list of changed keys is an input.
-/

public section

open Clean

namespace SP1Clean.Export.BootChangeCheck
open Air.Flat Circuit Semantics FormalModel FinalMemoryChange

/-- Original slots with borrowed intervals, followed by an authenticated sorted copy. -/
abbrev Input (n : Nat) := ProvablePair (BootChangeRows.Input n) (Opening n)

/-- One arbitrary field weight per public source interval. -/
abbrev Counts (s : MemorySnapshot) := fields (BootChangeSource.bank s).length

variable {n : Nat}

/-- Every comparison is local to one edit or two neighboring sorted entries. -/
@[expose] def circuit (n : Nat) : FormalAssertion SP1Field (Input n) :=
  ((BootChangeRows.circuit n).contramap (J := Input n) Prod.fst Prod.fst (fun _ _ => by simp only [circuit_norm])).conjunction
    ((BootChangeOrder.circuit n).contramap Prod.snd Prod.snd (fun _ _ => by simp only [circuit_norm]))

theorem assumptions (x : Input n SP1Field) : (circuit n).Assumptions x :=
  ⟨BootChangeRows.assumptions x.1, BootChangeOrder.assumptions x.2⟩

/-- The public guard is per direction. Exact balance is checked separately for
the weighted source bank and the unit-weight copy of the private slots. -/
@[expose] def Valid (s : MemorySnapshot) (x : Input n SP1Field) (counts : Counts s SP1Field) : Prop :=
  n < SP1Prime ∧ (circuit n).Spec x ∧
    LogUpBalanced (BootChangeSource.ledger s counts (BootChangeRows.queries x.1)) ∧
    LogUpBalanced (BootChangeOrder.ledger x.1.1 x.2)

/-- Both ledgers read the very cells checked by the local assertion. -/
theorem valid_iff_evaluated (s : MemorySnapshot) (x : Var (Input n) SP1Field)
    (counts : Var (Counts s) SP1Field) (env : Environment SP1Field) :
    Valid s (eval env x) (eval env counts) ↔
      n < SP1Prime ∧ (circuit n).Spec (eval env x) ∧
      LogUpBalanced ((BootChangeSource.ports s counts (BootChangeRows.queries x.1)).map (AbstractInteraction.eval env)) ∧
      LogUpBalanced ((BootChangeOrder.ports x.1.1 x.2).map (AbstractInteraction.eval env)) := by
  rw [BootChangeSource.eval_ports, BootChangeRows.eval_queries, BootChangeOrder.eval_ports]
  simp only [Valid, circuit_norm]

/-- Decode arbitrary checked cells into a minimal native patch. -/
theorem extract {s : MemorySnapshot} {x : Input n SP1Field} {counts : Counts s SP1Field} (ok : Valid s x counts) :
    ∃ slots : Vector (Option (MemLoc × BitVec 64)) n,
      x.1.1 = slots.map encodeSlot ∧ s.minimalPatch (slots.toList.filterMap id) = true := by
  obtain ⟨fits, ⟨rows, ordered⟩, paid, copied⟩ := ok
  obtain ⟨slots, eq, valid⟩ := BootChangeRows.extract fits paid rows
  rw [eq] at copied
  have distinct := BootChangeOrder.nodup_of_balanced slots fits (fun e h => (valid e h).1) copied ordered
  refine ⟨slots, eq, ?_⟩
  simpa only [MemorySnapshot.minimalPatch, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using
    And.intro distinct valid

/-- Quantify only auxiliary advice. The original opening remains the one used by
both providers, in its original order. -/
@[expose] def Accepts (s : MemorySnapshot) (words : Opening n SP1Field) : Prop :=
  ∃ intervals sorted counts, Valid s ((words, intervals), sorted) counts

/-- Deterministically extend the edit slots with both auxiliary ledgers. -/
@[expose] def supply (s : MemorySnapshot) (words : Opening n SP1Field) : Input n SP1Field × Counts s SP1Field :=
  let a := BootChangeRows.supply s words
  (((words, a.1), BootChangeOrder.sortedCopy words), a.2)

private theorem supply_of_patch (s : MemorySnapshot) (slots : Vector (Option (MemLoc × BitVec 64)) n)
    (fits : n < SP1Prime) (minimal : s.minimalPatch (slots.toList.filterMap id) = true) :
    let a := supply s (slots.map encodeSlot)
    Valid s a.1 a.2 := by
  simp only [MemorySnapshot.minimalPatch, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at minimal
  obtain ⟨paid, rows⟩ := BootChangeRows.supply_valid minimal.2
  obtain ⟨copied, ordered⟩ := BootChangeOrder.sortedCopy_valid slots
    (fun e h => (minimal.2 e h).1) minimal.1
  exact ⟨fits, ⟨rows, ordered⟩, paid, copied⟩

/-- Every minimal patch supplies the local witnesses and balances, and conversely. -/
theorem accepts_iff (s : MemorySnapshot) (words : Opening n SP1Field) :
    Accepts s words ↔ n < SP1Prime ∧
      ∃ slots : Vector (Option (MemLoc × BitVec 64)) n,
        words = slots.map encodeSlot ∧ s.minimalPatch (slots.toList.filterMap id) = true := by
  constructor
  · rintro ⟨_, _, _, ok⟩
    exact ⟨ok.1, extract ok⟩
  · rintro ⟨fits, slots, rfl, minimal⟩
    exact ⟨_, _, _, supply_of_patch s slots fits minimal⟩

theorem supply_valid {s : MemorySnapshot} {words : Opening n SP1Field} (ok : Accepts s words) :
    Valid s (supply s words).1 (supply s words).2 := by
  obtain ⟨fits, slots, rfl, minimal⟩ := (accepts_iff ..).mp ok
  exact supply_of_patch s slots fits minimal

/-- Read every occupied slot, preserving its position relative to other edits. -/
@[expose] def entries (words : Opening n SP1Field) : List (MemLoc × BitVec 64) :=
  words.toList.filterMap decodeSlot

private theorem roundTrip (x : Option (MemLoc × BitVec 64)) :
    decodeSlot (encodeSlot (p := SP1Prime) x) = x := by
  cases x <;> simp [encodeSlot, live, decodeSlot, decode_encode, Word.toBitVec64_ofBitVec64]

theorem decode_encodeSlots (slots : Vector (Option (MemLoc × BitVec 64)) n) :
    (slots.map (encodeSlot (p := SP1Prime))).map decodeSlot = slots := by
  exact Vector.ext fun i hi => by simp only [Vector.getElem_map, roundTrip]

theorem entries_encode (slots : Vector (Option (MemLoc × BitVec 64)) n) :
    entries (slots.map encodeSlot) = slots.toList.filterMap id := by
  rw [entries, Vector.toList_map, List.filterMap_map]
  exact congrArg (fun f => slots.toList.filterMap f) (funext roundTrip)

/-- Re-encoding detects malformed keys, nonbinary flags and hidden vacancy data. -/
@[expose] def check (s : MemorySnapshot) (words : Opening n SP1Field) : Bool :=
  let slots := words.map decodeSlot
  decide (n < SP1Prime) &&
    decide (toElements (M := Opening n) words = toElements (M := Opening n) (slots.map encodeSlot)) &&
    s.minimalPatch (entries words)

theorem check_iff (s : MemorySnapshot) (words : Opening n SP1Field) :
    check s words = true ↔ Accepts s words := by
  rw [accepts_iff]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, ProvableType.toElements_inj_iff]
  constructor
  · rintro ⟨⟨fits, eq⟩, ok⟩
    exact ⟨fits, words.map decodeSlot, eq, by
      simpa only [Vector.toList_map, List.filterMap_map, entries, Function.comp_def, id_eq] using ok⟩
  · rintro ⟨fits, slots, rfl, ok⟩
    rw [entries_encode]
    refine ⟨⟨fits, ?_⟩, ok⟩
    rw [decode_encodeSlots]

/-- The demand ledger of an arbitrary checked opening has exactly the native real
occurrence count and message totals of its reconstructed endpoint. -/
theorem matches_of_accepts {s : MemorySnapshot} {words : Var (Opening n) SP1Field} {env : Environment SP1Field}
    (ok : Accepts s (eval env words)) :
    BootChangePorts.Matches s (s.applyPatch ((eval env words).toList.filterMap decodeSlot)) words env := by
  obtain ⟨_, slots, eq, minimal⟩ := (accepts_iff ..).mp ok
  have decoded : entries (eval env words) = slots.toList.filterMap id := by
    rw [eq, entries_encode]
  change BootChangePorts.Matches s (s.applyPatch (entries (eval env words))) words env
  rw [decoded]
  exact BootChangePorts.matches_of_minimal eq minimal

/-- Any successful provider packing at a field-sized capacity admits advice for
both checks. No native verifier verdict or endpoint-validity assumption is used. -/
theorem populated {c : BootClaim} {r : BootProviders.RamCapacity} {b k : Nat}
    {h : BootExecution.HintOpening n b k} {bank : BootProviders.Bank c r}
    (fits : r.words < SP1Prime) (made : BootProviders.populate? c r h = some bank) :
    Accepts c.image.memorySnapshot (BootProviders.input c r h bank).ram.1.1.1 := by
  obtain ⟨slots, opened, eq⟩ := BootChangePorts.slots_of_populated made
  refine (accepts_iff ..).mpr ⟨fits, slots, eq, ?_⟩
  rw [MemorySnapshot.openPatch?_entries opened, MemorySnapshot.minimalPatch_patch]

/-- The full release language fits the public field guard. Even a dense image
uses at most one occupied source cell per byte of its boundary budget. -/
theorem release_bounds {c : BootClaim} (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (exec : c.Language) :
    (BootProviders.releaseCapacity c).words ≤ 32 + 2 * (2^29 - 1) ∧
    (BootProviders.releaseCapacity c).words < SP1Prime ∧
    (BootChangeSource.bank c.image.memorySnapshot).length ≤ 33 + 2 * (2^29 - 1) := by
  obtain ⟨hints, _, _, path, _⟩ := exec
  have support := path.1.1.endpoint_support (endpoint := c.boot hints) (by simp)
  let memory := c.image.memorySnapshot.memory
  change (memory.supportBelow (2^48)).card + 125 ≤ c.limits.boundaryBytes at support
  have ceiling : c.limits.boundaryBytes ≤ 2^29 + 124 := preset.2.2.2.2.2.2.2.2.2.1
  have slots : (BootProviders.releaseCapacity c).words ≤ 32 + 2 * (2^29 - 1) := by
    change 32 + (memory.supportBelow (2^48)).card + (c.limits.boundaryBytes - 125) ≤ _
    omega
  refine ⟨slots, slots.trans_lt (by decide), (BootChangeSource.length_le _).trans ?_⟩
  have words : (memory.wordSupport (2^45)).card ≤ (memory.supportBelow (2^48)).card := Finset.card_image_le
  change 33 + 2 * (memory.wordSupport (2^45)).card ≤ _
  omega

end SP1Clean.Export.BootChangeCheck
