/-
Authors: Devon Tuma
-/
module

public import BootTables.HintNodes
public import BootTables.ProviderInput
public import ToClean.Air.ProviderRead
public import ToClean.Air.LedgerInput

/-! # The shared hint node and suffix opening

The decoded tape determines candidate spans and suffix counters. Only the
local additions and cell wiring are checked here. The dense tape boundaries
and the sparse node endpoints are the two sides of the same extracted channel.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.HintNodes
open Air.Flat Circuit Gadgets BootHintShape BootHintSpans BootHintBalance Semantics FormalModel
attribute [local instance 2000] FiniteField.instDecidableEq

variable {m n q : Nat}

/-- Derive all span columns, with a total fallback on excessive node counts. -/
def spans (ns : List Nat) (m : Nat) : Bank m :=
  let xs := schedule (m - ns.length) ns.reverse
  ⟨Vector.ofFn (fun i => if i.val < ns.length then 1 else 0),
    if h : xs.length = m then ⟨xs.toArray, by simpa using h⟩ else Vector.replicate m blank⟩

private theorem spans_eq {ns : List Nat} {flags : Vector SP1Field m} {b : Bank m}
    (ok : Canonical ns flags b) : spans ns m = b := by
  rcases b with ⟨tags, ss⟩
  have eq : (Vector.ofFn (fun i : Fin m => if i.val < ns.length then (1 : SP1Field) else 0)) = tags := by
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn]
    exact (ok.2.1 ⟨i, hi⟩).symm
  have h : ss.toList = _ := ok.2.2.2.2
  simp only [spans, eq, ← h, Vector.length_toList, ↓reduceDIte, Vector.toArray_toList, Vector.mk_toArray]

private instance (x : AddressSum.Inputs SP1Field) : Decidable (AddressSum.Spec x) := by
  unfold AddressSum.Spec Address.Bounded
  infer_instance

private instance (x : TablePadding.Masks m SP1Field) : Decidable (TablePadding.Equations x) := by
  unfold TablePadding.Equations
  infer_instance

private instance (prev : fields 3 SP1Field) (t : SP1Field) (s : Span SP1Field) :
    Decidable (BootHintSpans.Step AddressSum.Spec prev t s) := by
  unfold BootHintSpans.Step
  infer_instance

private def checkSteps : List SP1Field → List (Span SP1Field) → Bool
  | [], [] => true
  | t :: ts, s :: ss => decide (BootHintSpans.Step AddressSum.Spec (start ss) t s) && checkSteps ts ss
  | _, _ => false

private theorem steps_iff (ts : List SP1Field) (xs : List (Span SP1Field)) :
    checkSteps ts xs = true ↔ Scan AddressSum.Spec ts xs := by
  induction ts generalizing xs with
  | nil => cases xs <;> simp [Scan, checkSteps]
  | cons t ts ih => cases xs <;> simp [Scan, checkSteps, ih]

private instance (b : Bank m) (bits : Vector SP1Field q) (bytes : Vector (fields 3 SP1Field) q) :
    Decidable (BootHintSuffix.Valid AddressSum.Spec b bits bytes) := by
  unfold BootHintSuffix.Valid
  infer_instance

/-- The local step equations use exactly the same spans as the suffix provider. -/
def check (ns : List Nat) (node : ProviderInput m) (tail : ProviderInput q) : Bool :=
  let b := spans ns m
  let bytes := BootHintSuffix.offsets ns q
  decide (TablePadding.Equations (node.mask, b.tags)) &&
    checkSteps b.tags.toList b.spans.toList &&
    StaticTable.checkWiring node.mask (BootHintCells.entry b) node.rows &&
    decide (BootHintSuffix.Valid AddressSum.Spec b tail.mask bytes) &&
    StaticTable.checkWiring tail.mask (BootHintSuffix.entry b bytes) tail.rows

/-- One initial point and one endpoint per node, plus every dense tape marker. -/
def cuts (m : Nat) (weights : Vector SP1Field (n + 1)) (ns : List Nat) :
    LogUpCircuit.Input channel.toRaw.arity (m + 1 + (n + 1)) SP1Field :=
  let b := spans ns m
  LogUpCircuit.ofLedger channel.toRaw _
    (BootHintCuts.ledger b.tags.toList b.spans.toList ++ marked weights)
    (by simp [BootHintCuts.ledger, marked]; omega)
    (by
      intro r mem
      rcases List.mem_append.mp mem with left | right
      · rcases List.mem_cons.mp left with rfl | h
        · rfl
        · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp h
          rfl
      · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp right
        rfl)

private theorem suffix_iff (ns : List Nat) (node : ProviderInput m) (tail : ProviderInput q)
    (ok : Canonical ns node.mask (spans ns m)) (small : ns.sum < 2^48) :
    let b := spans ns m
    let bytes := BootHintSuffix.offsets ns q
    BootHintSuffix.Valid AddressSum.Spec b tail.mask bytes ∧
      (∃ cs, StaticTable.Wired tail.mask (BootHintSuffix.entry b bytes) cs tail.rows) ↔
    BootHintSuffix.Installed AddressSum.Spec b q tail.mask.toList tail.rows := by
  constructor
  · rintro ⟨valid, cs, wired⟩
    exact ⟨_, _, cs, rfl, valid, wired⟩
  · rintro ⟨mask, bytes, cs, bits, valid, wired⟩
    have eq : mask = tail.mask := Vector.toList_inj.mp bits
    subst mask
    rw [BootHintSuffix.offsets_eq ok small valid]
    exact ⟨valid, cs, wired⟩

/-- The suffix's capacity need not equal the node capacity. -/
theorem check_iff (ns : List Nat) (node : ProviderInput m) (tail : ProviderInput q)
    (weights : Vector SP1Field (n+1)) (fit : total ns ≤ n) (small : n < 2^48)
    (bits : weights = Vector.ofFn fun i => if i.val ∈ ByteChunks.cuts ns then 1 else 0) :
    check ns node tail = true ∧ LogUpCircuit.Balanced (cuts m weights ns) ↔
      BootHintCells.Installed add weights
        (fun _ b => BootHintSuffix.Installed add b q tail.mask.toList tail.rows)
        m node.mask.toList node.rows := by
  simp only [check, cuts, Bool.and_eq_true, decide_eq_true_eq, StaticTable.checkWiring_iff,
    steps_iff, LogUpCircuit.ofLedger_balanced, add_eq]
  have tiny : ns.sum < 2^48 := lt_of_le_of_lt (Nat.le_add_left _ _) (fit.trans_lt small)
  constructor
  · rintro ⟨⟨⟨⟨⟨pad, steps⟩, cs, wire⟩, suffix⟩, next⟩, ledger⟩
    have valid : Valid AddressSum.Spec weights node.mask (spans ns m) := ⟨pad, steps, ledger⟩
    have ok := (valid_iff _ _ _ fit small _ bits).mp valid
    exact ⟨_, _, cs, rfl, valid, wire, (suffix_iff _ node tail ok tiny).mp ⟨suffix, next⟩⟩
  · rintro ⟨mask, b, cs, same, valid, wire, next⟩
    have eq : mask = node.mask := Vector.toList_inj.mp same
    subst mask
    have ok := (valid_iff _ _ _ fit small _ bits).mp valid
    obtain rfl := (spans_eq ok).symm
    obtain ⟨suffix, wired⟩ := (suffix_iff _ node tail ok tiny).mpr next
    exact ⟨⟨⟨⟨⟨valid.1, valid.2.1⟩, cs, wire⟩, suffix⟩, wired⟩, valid.2.2⟩

end SP1Clean.Export.BootTables.HintNodes
