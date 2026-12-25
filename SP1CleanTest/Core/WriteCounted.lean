module

meta import SP1Clean.Proofs.Completeness.WriteCountedHints
meta import Clean.Air.WitnessGeneration
public import SP1Clean.Proofs.Completeness.WriteCountedHints
public import Clean.Air.WitnessGeneration

/-! # Counted WRITE demand regressions

Exercise the registered read and supply generators against their real prepared hint tables.
The same read is requested twice and two disjoint intervals share an address.
-/

public section

open Clean

namespace SP1CleanTest.Core.WriteCounted

open Circuit Air.Flat Air.Flat.WitnessGeneration SP1Clean SP1Clean.WriteProbe

private def record (key lo hi value : ℕ) : Readback SP1Field :=
  ⟨Address.ofNat key, 0, lo, 0, hi, #v[(value : SP1Field), 0, 0, 0]⟩

private def read (key clock value : ℕ) : Read SP1Field :=
  ⟨Address.ofNat key, Address.ofNat clock, #v[(value : SP1Field), 0, 0, 0]⟩

private def records : List (Readback SP1Field) := [record 12 0 20 7, record 12 21 40 9, record 65536 1 50 3]

private def reads : List (Read SP1Field) := [read 12 1 7, read 12 21 9, read 12 1 7, read 65536 40 3, read 12 18 7]

private def generates {Input : TypeMap} [ProvableType Input] (generation : Generation SP1Field Input) (demand : Demand SP1Field)
    (hint : ProverHint SP1Field) (expected : Input SP1Field) : Bool :=
  match generation with
  | .demand mode =>
    let env := ProverEnvironment.fromArray demand.message (.empty SP1Field) hint
    mode.accepts demand (.empty SP1Field) hint &&
      evalInput (mode.input (varFromOffset mode.Message 0)) env 0 demand.count == (toElements expected).toArray
  | .preallocated _ => false

/-- Evaluate both generators against the hints prepared for these physical occurrences. -/
def check : Except String Bool := do
  let some requests := Counted.route? records reads | throw "missing positive fixture read"
  let supply := Counted.allocated records requests
  let inputs := Counted.probes records requests
  let hint := readNamedRows (← Counted.prepareHints records requests)
  let allSupply := supply.all fun r => generates ReadbackSupply.generation
    ⟨(readbackChannel (p := SP1Prime)).name, (toElements r.receipt).toArray, 1⟩ hint r
  let allReads := inputs.all fun r => generates WriteProbe.generation
    ⟨(readChannel (p := SP1Prime)).name, (toElements r.read).toArray, -1⟩ hint (r, 1)
  return (supply.map (·.count.val) == [3, 1, 1]) && inputs.map Inputs.read == reads &&
    (Counted.physical supply).length == 4 && (physicalInputs inputs).length == 8 && allSupply && allReads

example : check = .ok true := by native_decide

-- Rule out every candidate using the original key, value and upper clock.
private theorem rejects (r : Read SP1Field) (miss : ∀ s ∈ records,
    s.key ≠ r.key ∨ s.value ≠ r.value ∨
    Address.toNat (ReadbackSupply.populate s 0).version.upper < Address.toNat r.clock) :
    (Counted.route? records [r]).isNone = true := by
  have absent : records.findFinIdx? (fun s => Counted.Covers s r) = none := by
    apply List.findFinIdx?_eq_none_iff.mpr
    intro s member found
    obtain ⟨⟨_, _, _, _, _, _, _, upper, _⟩, same⟩ := of_decide_eq_true found
    rcases miss s member with key | value | late
    · exact key (congrArg Read.key same)
    · exact value (congrArg Read.value same)
    · exact (Nat.not_le_of_lt late) upper
  simp [Counted.route?, List.mapM_cons, absent]

example : (Counted.route? records [read 12 21 7]).isNone = true := rejects _ (by decide +kernel)
example : (Counted.route? records [read 65536 51 3]).isNone = true := rejects _ (by decide +kernel)

end SP1CleanTest.Core.WriteCounted
