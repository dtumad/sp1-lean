module

public import BootTables.HintWords
public import BootTables.Ram
public import BootTables.EditGates
public import BootTables.RamGates
public import SP1Clean.Export.BootQueueTerminal
public import SP1Clean.Export.BootPayloadTerminal
public import SP1Clean.Export.BootWriteTerminal

/-! # Opening the three boot terminal rows

All auxiliary counters use the same advice masks and RAM byte opening as
the physical providers. Their checks use the local polynomial gates of
Clean's zero test, address adder and clock range check. Each valid
opening determines a unique tuple of terminal values.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.Terminals
open Air.Flat Circuit Gadgets Semantics Machine FormalModel BootExecution
open CleanArkLib.TableSystem
attribute [local instance 2000] FiniteField.instDecidableEq

/-- One checked contribution to the live RAM support. -/
@[expose] def lane (x : BootRamLanes.Lane SP1Field) : Prop := ∃ aux, Gates.Holds BootRamLanes.lane x aux

private theorem lane_eq : lane = BootRamLanes.lane.Spec := by
  have closed : Gates.Local BootRamLanes.lane :=
    ⟨BootRamLanes.lookups .., BootRamLanes.interactions ..⟩
  funext x
  exact propext (Gates.exists_iff _ closed x (BootRamLanes.assumptions x))

variable {c : BootClaim} {l : Layout}

/-- The physical RAM provider supplies the original and replacement bytes.
The additional zero tests and additions see exactly those fields. -/
@[expose] def Charged (c : BootClaim) (l : Layout) (w : EditWitness c l) (cells : Array SP1Field)
    (z : BootPayload.Measurements SP1Field) : Prop :=
  publicProvider c l.tables Ram.position cells fun m flags rows =>
    BootRamCells.WithChecks c.image.memorySnapshot w.edits m
      (EditGates.Valid c.image.memorySnapshot) (RamGates.Valid c.image.memorySnapshot) flags rows fun edits =>
      BootPayload.Checked (l := l) lane HintWords.coordinate HintNodes.add c w.advice edits z

/-- Exact meaning on any opening, even before checking the physical table ledger. -/
theorem charged_iff (w : EditWitness c l) (cells : Array SP1Field)
    (controls : w.Controls) (small : c.limits.boundaryBytes ≤ 2^29+124)
    (queues : l.advice.queue ≤ c.limits.boundaryBytes)
    (outputs : l.advice.output ≤ c.limits.boundaryBytes) (z : BootPayload.Measurements SP1Field) :
    Charged c l w cells z ↔ Ram.Installed c l.tables w.edits cells ∧
      BootPayload.Measured c.limits.boundaryBytes
        ((c.boot w.hints).resources .boundaryBytes) (w.packed.target.resources .boundaryBytes) z := by
  have edit (s : MemorySnapshot) : @EditGates.Valid l.words s = @BootChangeCheck.Valid l.words s :=
    funext fun x => funext fun counts => propext (EditGates.valid_iff s x counts)
  have ram (m : Nat) (s : MemorySnapshot) : @RamGates.Valid l.words m s = @BootRamTarget.Valid l.words m s :=
    funext fun x => funext fun bank => propext (RamGates.valid_iff s x bank)
  simp only [Charged, lane_eq, HintWords.coordinate_eq, HintNodes.add_eq, edit, ram]
  unfold Ram.Installed publicProvider Slots.Provider
  simp only [← exists_and_right, and_assoc]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  apply BootRamCells.withBytes_iff
  intro intervals sorted counts bytes edit checked
  exact BootPayload.checked_iff w controls small queues outputs
    (x := ((w.edits, intervals), sorted)) rfl edit checked z

/-- The two checked hint counts, the word count and the full allocation ceiling. -/
@[expose] def Queues (c : BootClaim) (w : EditWitness c l) (q : BootQueueSeal.Counters SP1Field) : Prop :=
  BootQueueSeal.Checked c w.advice HintWords.coordinate HintNodes.add q

theorem queues_iff (w : EditWitness c l) (controls : w.Controls)
    (small : ByteChunks.cost c.publicInputs.hints + l.advice.queue < SP1Prime)
    (alloc : c.limits.allocatedHints < SP1Prime) (q : BootQueueSeal.Counters SP1Field) :
    Queues c w q ↔ q = BootQueueSeal.encode c
      (c.boot w.hints).host.io.hints w.packed.target.host.io.hints := by
  rw [Queues, HintWords.coordinate_eq, HintNodes.add_eq]
  exact BootQueueSeal.checked_iff c w.advice controls.2 small alloc q

/-- The private cursor reads the actual outgoing clock limbs of the header. -/
@[expose] def Clock (cells : Array SP1Field) : Prop :=
  ∃ aux, Gates.Holds ClockParts.circuit
    (BootWriteCursor.parts (SlotEnsemble.header SP1PublicIO (Environment.fromArray cells (.empty SP1Field)))) aux

theorem clock_iff (cells : Array SP1Field) :
    Clock cells ↔ ClockParts.circuit.Spec
      (BootWriteCursor.parts (SlotEnsemble.header SP1PublicIO (Environment.fromArray cells (.empty SP1Field)))) := by
  have closed : Gates.Local (ClockParts.circuit (p := SP1Prime)) := by
    constructor
    · simp [Gates.ops, ClockParts.circuit, ClockParts.main, ToBits.rangeCheck,
        ToBits.toBits, ToBits.main, Equality.main, circuit_norm]
    · exact ClockParts.circuit.base.interactions_eq_nil_of_channels_eq_nil rfl _ _
  exact Gates.exists_iff _ closed _ trivial

theorem clock_of_header (w : EditWitness c l)
    (header : SlotEnsemble.header SP1PublicIO (Environment.fromArray w.cells.toArray (.empty SP1Field)) =
      bootHeader c w.cells.toArray) : Clock w.cells.toArray := by
  rw [clock_iff, header, ← w.header_eq]
  obtain ⟨_, _, _, _, _, _, _, lo, ml, mh, hi, _⟩ :=
    SP1StateBoundary.ofExecution_limbBounds (p := SP1Prime) (c.boot w.hints) w.packed.target c.commitments
  exact ⟨lo, ml, mh, hi⟩

/-- This is the same terminal clock and cursor at both ends of the WRITE channel. -/
@[expose] def cursor (c : BootClaim) (w : EditWitness c l) : WriteEffects.StreamCursor SP1Field :=
  BootWriteCursor.cursor c w.advice (BootWriteCursor.parts
    (SlotEnsemble.header SP1PublicIO (Environment.fromArray w.cells.toArray (.empty SP1Field)))).address

theorem cursor_eq (w : EditWitness c l) (controls : w.Controls) (clock : Clock w.cells.toArray) :
    cursor c w = WriteEffects.finalCursor w.packed.target.clock
      (.fromEndpoints (c.boot w.hints).host w.packed.target.host) :=
  BootWriteCursor.cursor_eq c w.advice controls.2 w.hints haltPc (endpointClock w.cells.toArray)
    (BootChangeCheck.entries w.edits) _ (BootWriteCursor.clock_eq _ ((clock_iff _).mp clock))

end SP1Clean.Export.BootTables.Terminals
