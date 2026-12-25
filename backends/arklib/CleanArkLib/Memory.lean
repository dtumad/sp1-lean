module

public import CleanArkLib.Machine
public import ToClean.Examples.Memory

/-! # Public installation of the two-cell memory

The same four slots cover every private request sequence. The verifier checks the
header and occupied rows, without access to the sequence. Sorting the accepted
rows by their authenticated clocks recovers the exact private trace.
-/

@[expose] public section

open Clean hiding Table

namespace CleanArkLib.Memory

open Air.Flat Air.Flat.MemoryExample Air.Flat.SlotEnsemble

/-- One access table, with four slots regardless of its actual height. -/
def caps : Vector Nat ensemble.tables.length := #v[4]

/-- Five public fields followed by four masks and four six-cell rows. -/
abbrev Assignment := Vector F (width ensemble caps)

private theorem bounded : ∀ n ∈ caps.toList, n ≤ UInt64.size := by
  intro n mem
  obtain rfl := List.mem_singleton.mp (show n ∈ [4] from mem)
  decide

private theorem fits {w : EnsembleWitness ensemble} {input : Header F} (valid : w.Valid .logUp input) :
    Fits w caps := by
  obtain ⟨events, run, perm⟩ := recover valid
  obtain ⟨table, tables⟩ := List.length_eq_one_iff.mp (show w.tables.length = 1 from w.same_length.symm)
  have count := perm.length_eq
  simp only [decoded, tables, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
    length_emit] at count
  intro pair member
  rw [tables] at member
  obtain rfl := List.mem_singleton.mp (show pair ∈ [(table, 4)] from member)
  exact count.trans_le run.2.2

/-- Every successful compilation fits the one public installation. -/
theorem covers (input : Header F) : TableSystem.Slots.Covers realizes.compiler caps input :=
  fun _ _ built => fits (compiled built).2.1

/-- The same slot language theorem covers even the empty and full cases. -/
theorem language_iff (input : Header F) :
    (∃ cells, (TableSystem.Slots.system ensemble).satisfies caps input () cells) ↔
      ∃ events, Interpretation machine boundary admissible input events :=
  TableSystem.Slots.language_iff realizes free caps bounded input (covers input)

/-- Use Clean's generic field packing, including the prefix mask. -/
def pack (w : EnsembleWitness ensemble) : Assignment :=
  ⟨assignment w caps, assignment_size w caps⟩

/-- Compute the private assignment from ordinary data. -/
def encode? (input : Header F) (events : List Access) : Option Assignment :=
  (compile input events).map pack

/-- The executable verifier consumes only the public header and field vector. -/
def check (input : Header F) (cells : Assignment) : Bool :=
  TableSystem.Slots.check ensemble caps free input cells

/-- This Boolean decides the actual ArkLib satisfaction predicate on all submissions. -/
theorem check_iff (input : Header F) (cells : Assignment) :
    check input cells = true ↔ (TableSystem.Slots.system ensemble).satisfies caps input () cells :=
  TableSystem.Slots.check_iff ensemble caps free bounded input cells

/-- Read the occupied field rows and order the requests by clock. -/
def extract (cells : Assignment) : List Access :=
  let env := Environment.fromArray cells.toArray (.empty F)
  chronology ((rows ensemble caps env).flatMap fun table => table.map decode)

private theorem extract_rows {cells : Assignment} {w : EnsembleWitness ensemble}
    (same : w.tables.map Table.table =
      rows ensemble caps (Environment.fromArray cells.toArray (.empty F))) :
    extract cells = chronology (decoded w) := by
  simp only [extract, ← same, decoded, List.flatMap_map]

/-- Arbitrary accepted cells recover an admissible trace with the same read values. -/
theorem sound {input : Header F} {cells : Assignment}
    (sat : (TableSystem.Slots.system ensemble).satisfies caps input () cells) :
    Interpretation machine boundary admissible input (extract cells) := by
  obtain ⟨header, _, w, built, checked⟩ :=
    (TableSystem.Slots.satisfies_iff_native ensemble caps free bounded input cells).mp sat
  obtain ⟨same, physical⟩ := (WitnessGeneration.assembleCells?_eq_some_iff ..).mp built
  obtain ⟨counts, constraints, balanced⟩ := (EnsembleCheck.checkWitness_iff ..).mp checked
  obtain ⟨events, run, perm⟩ :=
    recover (w := w) ⟨counts, same.trans header, constraints, balanced⟩
  rw [extract_rows physical, chronology_eq run perm]
  exact run

/-- An honest encoding preserves all operations and passes the standalone verifier. -/
theorem encoded {input : Header F} {events : List Access} {cells : Assignment}
    (built : encode? input events = some cells) :
    extract cells = events ∧ (TableSystem.Slots.system ensemble).satisfies caps input () cells := by
  obtain ⟨w, compiledOK, rfl⟩ := Option.map_eq_some_iff.mp built
  obtain ⟨run, valid, same⟩ := compiled compiledOK
  have fit := fits valid
  constructor
  · rw [extract_rows (cells := pack w) (w := w) (opens_assignment w caps fit).2.1.symm]
    exact chronology_eq run (List.Perm.of_eq same)
  · exact (TableSystem.Slots.packed_iff ensemble caps free bounded w fit input).mpr
      ⟨valid.2.1, (EnsembleCheck.checkWitness_iff ..).mpr ⟨valid.1, valid.2.2⟩⟩

/-- Fix any particular private execution. A successful extraction from accepted cells
exists precisely for that trace, even if another trace has the same public endpoints. -/
theorem trace_iff (input : Header F) (events : List Access) :
    Interpretation machine boundary admissible input events ↔
      ∃ cells, extract cells = events ∧ (TableSystem.Slots.system ensemble).satisfies caps input () cells := by
  constructor
  · intro run
    obtain ⟨w, built⟩ := realizes.compiler.complete input events run
    exact ⟨pack w, encoded (input := input) (events := events) (congrArg (Option.map pack) built)⟩
  · rintro ⟨cells, rfl, sat⟩
    exact sound sat

end CleanArkLib.Memory
