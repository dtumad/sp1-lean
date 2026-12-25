/-
Authors: Devon Tuma
-/
module

public import BootTables

/-! # Checking boot guards before the channel challenges

The header, private tape, endpoint and memory edits determine the queue and payload
measurements. The checker reads those fields and tests the local bounds directly.
It neither executes an instruction nor checks a signed balance. The proof below
removes the existential terminal tuples from the public table relation.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.GuardRead
open Air.Flat Circuit Gadgets Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload BootResourceGuard
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

variable {c : BootClaim} {l : Layout} (w : EditWitness c l)

/-- The declared capacity bounds never depend on an assignment. -/
@[expose] def setup (c : BootClaim) (l : Layout) : Prop :=
  c.limits.LE InstalledAssembly.fixedProviderPreset ∧ l.Safe c ∧ Packed.InRange c l

private instance (c : BootClaim) (l : Layout) : Decidable (setup c l) := by
  unfold setup ResourceLimits.LE Packed.InRange
  infer_instance

/-- Initial and final byte charges use the decoded endpoints of this opening. -/
def fits : Prop :=
  BoundaryPayload.EndpointsFit c.limits.boundaryBytes
    ((c.boot w.hints).resources .boundaryBytes) (w.packed.target.resources .boundaryBytes)

private instance : Decidable (fits w) := by
  unfold fits
  infer_instance

def queues : BootQueueSeal.Counters SP1Field :=
  BootQueueSeal.encode c (c.boot w.hints).host.io.hints w.packed.target.host.io.hints

def totals : BootPayload.Measurements SP1Field :=
  (Address.ofNat ((c.boot w.hints).resources .boundaryBytes),
    Address.ofNat (w.packed.target.resources .boundaryBytes))

theorem measured (fit : fits w) :
    BootPayload.Measured c.limits.boundaryBytes ((c.boot w.hints).resources .boundaryBytes)
      (w.packed.target.resources .boundaryBytes) (totals w) :=
  ⟨fit, rfl⟩

theorem queues_iff (bounds : setup c l) (good : w.Controls) (q : BootQueueSeal.Counters SP1Field) :
    Terminals.Queues c w q ↔ q = queues w :=
  Terminals.queues_iff w good (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bounds.2.2.1)
    (Nat.lt_of_le_of_lt bounds.1.2.2.2.2.1 (by decide)) q

private def controls : Bool :=
  (List.finRange l.words).all (fun i => CleanArkLib.TableSystem.Gates.check BootChangeZero.row w.edits[i.val])
    && w.advice.check c

private theorem controls_eq : controls w = true ↔ w.Controls := by
  simp only [controls, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    CleanArkLib.TableSystem.Gates.check_iff BootChangeZero.row ⟨rfl, rfl⟩ _ trivial,
    Advice.check_iff, EditWitness.Controls, BootChangeZero.circuit_spec]
  rfl

private def clock : Bool :=
  let p := BootWriteCursor.parts (BootGuards.header w)
  decide (p.low.val < 2^16 ∧ p.midLow.val < 2^8 ∧ p.midHigh.val < 2^8 ∧ p.high.val < 2^16)

private theorem clock_eq : clock w = true ↔ Terminals.Clock w.cells.toArray := by
  rw [Terminals.clock_iff]
  simp only [clock, decide_eq_true_eq]
  rfl

private def resources : Prop :=
  QueueFits c.limits (c.publicInputs.hints ++ w.hints) ∧
    QueueFits c.limits w.endpoint.remainingHints ∧
    PrefixMask.length w.advice.repliesUsed ≤ c.limits.requests ∧
    c.output.length + w.endpoint.stdout.length + w.endpoint.stderr.length ≤ c.limits.outputBytes ∧
    1 ≤ endpointClock w.cells.toArray ∧ endpointClock w.cells.toArray - 1 ≤ c.limits.ticks ∧
    endpointClock w.cells.toArray < 2^48

private instance : Decidable (resources w) := by
  unfold resources QueueFits
  infer_instance

/-- No independent timing, program counter or resource values can be chosen here. -/
private def checkFrame : Bool :=
  decide (1 < endpointClock w.cells.toArray) &&
    decide (toElements (M := SP1PublicIO) (BootGuards.header w) =
      toElements (M := SP1PublicIO) (bootHeader c w.cells.toArray)) &&
    decide (BootSailGuard.guard w.advice = 0) && decide (resources w)

private theorem frame_iff (bounds : setup c l) (good : w.Controls)
    (bounded : Terminals.Clock w.cells.toArray) (fit : fits w) :
    checkFrame w = true ↔ BootGuards.Checked HintNodes.add c w.advice (BootGuards.header w) := by
  have small : c.limits.boundaryBytes ≤ 2^29 + 124 := bounds.1.2.2.2.2.2.2.2.2.2.1
  rw [HintNodes.add_eq, BootGuards.checked_iff w good ((Terminals.clock_iff _).mp bounded)
    (small.trans_lt (by decide)) (measured w fit)]
  simp only [checkFrame, Bool.and_eq_true, decide_eq_true_eq, ProvableType.toElements_inj_iff,
    and_assoc, BootGuards.Valid]
  refine and_congr_right fun advance => and_congr_right fun header => ?_
  exact and_congr (BootSailGuard.header_iff w good advance header).symm
    (BootResourceGuard.check_iff w fit.2.2.1 fit.2.2.2).symm

/-- All deterministic guards outside the row and provider checks. -/
@[expose] def Ok : Prop :=
  setup c l ∧ w.Controls ∧ Terminals.Clock w.cells.toArray ∧ fits w ∧
    BootGuards.Checked HintNodes.add c w.advice (BootGuards.header w) ∧
    Declarations.Installed c l.tables w.cells.toArray

def check : Bool :=
  decide (setup c l) && controls w && clock w && decide (fits w) && checkFrame w &&
    Declarations.check c l.tables w.cells.toArray

theorem check_iff : check w = true ↔ Ok w := by
  simp only [check, Ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc, controls_eq,
    clock_eq, Declarations.check_iff]
  exact and_congr_right fun bounds => and_congr_right fun good => and_congr_right fun bounded =>
    and_congr_right fun fit => and_congr (frame_iff w bounds good bounded fit) Iff.rfl

/-- Both terminal tuples are determined even on a noncanonical successful submission. -/
theorem satisfies_iff (layout : Packed.Policy) (c : BootClaim) (v : EditWitness c (layout c)) :
    Public.Satisfies layout c v ↔ Ok v ∧ Public.Tables layout c v (queues v) (totals v) := by
  constructor
  · rintro ⟨preset, safe, q, z, valid⟩
    obtain ⟨_, eq, cost, _⟩ := (Packed.withTerminals_iff layout c preset safe v q z).mp
      ((Public.holds_iff layout c v q z preset safe).mp valid)
    obtain ⟨range, good, bounded, _, frame, tables, decls⟩ := valid
    refine ⟨⟨⟨preset, safe, range⟩, (controls_iff _).mp good, bounded, cost.1, frame, decls⟩, ?_⟩
    have qeq : q = queues v := eq
    have zeq : z = totals v := cost.2
    rwa [← qeq, ← zeq]
  · rintro ⟨⟨⟨preset, safe, range⟩, good, bounded, _, frame, decls⟩, tables⟩
    exact ⟨preset, safe, _, _, range, (controls_iff _).mpr good, bounded,
      (queues_iff v ⟨preset, safe, range⟩ good _).mpr rfl, frame, tables, decls⟩

end SP1Clean.Export.BootTables.GuardRead
