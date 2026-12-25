/-
Authors: Devon Tuma
-/
module

public import ToClean.Air.OrderedProvider
public import ToClean.Air.ProviderRead
public import ToClean.Air.LedgerInput

/-! # Reading the ledgers of packed providers

Keep the ordered and unordered rules separate. Both consume a signed message for
each candidate and destination. The ranked rule also includes each gate's running
ordinal. The local wiring has the same executable checker for either rule.
-/

public section

namespace Clean.Air.Flat.PackedRows
open Circuit Gadgets

variable {F : Type} [FiniteField F] {Msg Row : TypeMap} [ProvableType Msg] [ProvableType Row]
  {m : Nat} (src : List (F × Msg F)) (b : Bank Row m F) (f : Row F → Msg F)

/-- Ranked streams include the ordinal in every message. -/
def readRanked (ch : Channel F (ProvablePair field Msg)) (n : Nat) (len : src.length = n) :
    LogUpCircuit.Input ch.toRaw.arity (n + m) F :=
  LogUpCircuit.ofLedger ch.toRaw _ (ledger ch src (project f b))
    (by simp [ledger_length, project, len]) (by
      intro r mem
      rcases List.mem_append.mp mem with h | h <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp h <;> rfl)

omit [ProvableType Row] in
theorem readRanked_iff [DecidableEq F] (ch : Channel F (ProvablePair field Msg)) (n : Nat) (len : src.length = n) :
    LogUpCircuit.Balanced (readRanked src b f ch n len) ↔ LogUpBalanced (ledger ch src (project f b)) :=
  LogUpCircuit.ofLedger_balanced ..

/-- Independently ordered rows require only the projected messages. -/
def readMessages (ch : Channel F Msg) (n : Nat) (len : src.length = n) :
    LogUpCircuit.Input ch.toRaw.arity (n + m) F :=
  LogUpCircuit.ofLedger ch.toRaw _ (messages ch src (project f b))
    (by simp [messages_length, project, len]) (by
      intro r mem
      rcases List.mem_append.mp mem with h | h <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp h <;> rfl)

omit [ProvableType Row] in
theorem readMessages_iff [DecidableEq F] (ch : Channel F Msg) (n : Nat) (len : src.length = n) :
    LogUpCircuit.Balanced (readMessages src b f ch n len) ↔ LogUpBalanced (messages ch src (project f b)) :=
  LogUpCircuit.ofLedger_balanced ..

private instance (x : TablePadding.Masks m F) : Decidable (TablePadding.Equations x) := by
  unfold TablePadding.Equations
  infer_instance

/-- Both the true and the rounded heights are enforced by the mask equations. -/
def checkPadding (flags tags : Vector F m) : Bool := decide (TablePadding.Equations (flags, tags))

theorem checkPadding_iff (flags tags : Vector F m) :
    checkPadding flags tags = true ↔ TablePadding.Equations (flags, tags) := by
  simp only [checkPadding, decide_eq_true_eq]

/-- Check only the occupied physical prefix, including the native read counts. -/
def checkCells (flags : Vector F m) (rows : List (Array F)) : Bool :=
  StaticTable.checkWiring flags (fun i => gate b.1[i.val] b.2[i.val]) rows

theorem checkCells_iff (flags : Vector F m) (rows : List (Array F)) :
    checkCells b flags rows = true ↔
      ∃ cs, StaticTable.Wired flags (fun i => gate b.1[i.val] b.2[i.val]) cs rows :=
  StaticTable.checkWiring_iff ..

end Clean.Air.Flat.PackedRows
