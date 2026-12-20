module

meta import Clean.Air.WitnessGeneration.Validation
meta import SP1Clean.Proofs.Chips.FixedProgramProvider.Preprocessed
meta import SP1CleanTest.Core.ComponentExport
meta import ToClean.Air.SlotChannelScan
public import SP1Clean.Proofs.Chips.FixedProgramProvider.Preprocessed
public import SP1CleanTest.Core.ComponentExport
public import ToClean.Air.SlotChannelScan
import ToClean.Air.MessageIndex
public import ToClean.Circuit.VerifierInteractions

/-! # Program preprocessing and count export

These fixtures export the production fixed-column component through Clean. Three literal
instructions and an empty inventory exercise unused rows, repeated requests and first-row
padding. Rust compares them with SP1's independent preprocessing, AIR and count generation.
The same built-in scheduler also handles a sparse, unordered ROM with colliding low PC limbs.
-/

public section

open Clean

namespace SP1CleanTest.Core.ProgramExport

open Circuit Air.Flat SP1Clean SP1Clean.Semantics SP1Clean.Channels

/-- Individual public fetch requests, retaining repeats. -/
abbrev Requests (n : ℕ) := ProvableVector ProgramMsg n

/-- ADDI x1,x2,7; ADD x1,x2,x3; ECALL. The last instruction is unused in the count fixture. -/
@[expose] def image : ProgramImage := ⟨[(65536, 0x00710093), (65540, 0x003100b3), (65544, 0x73)], 65536, []⟩

/-- No decoded instruction is available to serve a request. -/
@[expose] def emptyImage : ProgramImage := ⟨[], 65536, []⟩

/-- Sparse addresses retain source order and use all three PC limbs. -/
@[expose] def sparseImage : ProgramImage :=
  ⟨[(0x200040004, 0x00710093), (0x10004, 0x003100b3), (0x10000000c, 0x73)], 0x200040004, []⟩

/-- Public requests contribute one Program pull each. -/
@[expose] def verifier (n : ℕ) : Verifier.Program SP1Field (Requests n) where
  Spec _ _ := True
  soundness := by intros; trivial
  main requests := Verifier.ofInteractions
    (requests.toList.map fun request => (programChannel.pulled request).toRaw)
    (by
      intro interaction member env
      obtain ⟨request, _, rfl⟩ := List.mem_map.mp member
      simp [circuit_norm, ChannelInteraction.Requirements])

/-- Close the Program channel with the production fixed provider. -/
@[expose] def ensemble (rom : ProgramImage) (n : ℕ) : Ensemble SP1Field (Requests n) where
  tables := [FixedProgramProvider.Preprocessed.component rom]
  unique_names := by simp
  channels := [programChannel.toRaw]
  verifier := verifier n
  unique_channel_names := by simp
  tables_channels := by
    intro component member
    obtain rfl := List.mem_singleton.mp member
    change (FixedProgramProvider.Preprocessed.circuit rom).channels ⊆ _
    rw [FixedProgramProvider.Preprocessed.circuit_channels]
  verifier_channels := by
    intro channel member
    rw [Verifier.Program.mem_channels_iff, Operations.channels] at member
    change channel ∈ ((verifier n).circuitOperations.interactions.map (·.channel)) at member
    simp only [Verifier.Program.circuitOperations, Verifier.Program.operations, verifier,
      Verifier.ofInteractions_interactions, List.map_map, Function.comp_def] at member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    exact List.mem_singleton.mpr rfl

/-- Raw acceptance covers every constraint and Program occurrence. -/
@[expose] def description (rom : ProgramImage) (n : ℕ) : EnsembleCheck (ensemble rom n) where
  lookups := []
  lookups_unique := by simp
  lookups_complete := by
    simp only [ensemble, List.mem_singleton]
    rintro component rfl
    simp [FixedProgramProvider.Preprocessed.component_lookups]

/-- Use Clean's unmodified preallocation and demand scheduling. -/
@[expose] def generate (rom : ProgramImage) {n : ℕ} (requests : Requests n SP1Field) :
    Except String (EnsembleWitness (ensemble rom n)) :=
  WitnessGeneration.generate (ensemble rom n) 8 requests ()
    |>.mapError toString

/-- Two repeated ADDI fetches and one ADD fetch leave ECALL unused. -/
@[expose] def requests : Requests 3 SP1Field :=
  let first := FixedProgramProvider.Preprocessed.message (p := SP1Prime) image 0
  let second := FixedProgramProvider.Preprocessed.message (p := SP1Prime) image 1
  #v[first, first, second]

/-- Requests are independent of physical ROM order and repeat the high-address ECALL. -/
@[expose] def sparseRequests : Requests 4 SP1Field :=
  let first := FixedProgramProvider.Preprocessed.message (p := SP1Prime) sparseImage 0
  let second := FixedProgramProvider.Preprocessed.message (p := SP1Prime) sparseImage 1
  let third := FixedProgramProvider.Preprocessed.message (p := SP1Prime) sparseImage 2
  #v[third, first, third, second]

/-- The production ROM's arithmetic fixed-cell checks run on the submitted row values.
Changing a fixed PC limb fails structural assembly. Changing its counter preserves the
fixed cells and fails the routed Program balance. A partial physical row is rejected. -/
private def fixedColumnChecks : Bool := Id.run do
  let .ok w := generate image requests | return false
  let [t] := w.tables | return false
  let first :: rest := t.table | return false
  let .preallocated mode := t.component.generation | return false
  let counter := size t.component.Input - 1
  let some count := first[counter]? | return false
  let some fixed := first[0]? | return false
  let wrongPC := first.setIfInBounds 0 (fixed + 1)
  let wrongCount := first.setIfInBounds counter (count + 1)
  let fixedOps := ((FixedCellConstraints.circuit mode 0 t.component.width).main
    (varFromOffset (fields t.component.width) 0)).operations t.component.width
  let agrees (r : Array SP1Field) := fixedOps.constraints.all fun e => e.eval (.fromArray r (.empty _)) == 0
  let assemble (r : Array SP1Field) := WitnessGeneration.assembleCells? (ensemble image 3) requests [r :: rest]
  return agrees first && !agrees wrongPC && agrees wrongCount &&
    (assemble first).any (description image 3).checkWitness && (assemble wrongPC).isNone &&
    (assemble first.pop).isNone && (assemble wrongCount).any (fun candidate => !(description image 3).checkWitness candidate)

example : fixedColumnChecks = true := by native_decide

/-- Run the aggregate arithmetic circuit with a production ROM and repeated public
fetches. The padding cells may vary, while a hole, a changed PC and a forged count
each fail on their own. Setup rejects an unrepresentable public capacity. -/
private def slotCircuitChecks : Bool := Id.run do
  let ens := ensemble image 3
  let capacity := 33
  let caps : Vector Nat ens.tables.length := #v[capacity]
  let some c := SlotEnsemble.circuit? ens caps | return false
  let .ok w := generate image requests | return false
  let [t] := w.tables | return false
  let honest := SlotEnsemble.assignment w caps
  let start := size (Requests 3)
  let first := start + capacity
  let counter := first + size t.component.Input - 1
  let vacant := first + t.table.length * t.component.width
  let some pc := honest[first]? | return false
  let some mult := honest[counter]? | return false
  let program := c.main (varFromOffset (fields (SlotEnsemble.width ens caps)) 0)
  let ops := program.operations honest.size
  let checks (a : Array SP1Field) :=
    let env := Environment.fromArray (program.witgen (.empty _) (.empty _) a) (.empty _)
    ops.constraints.all fun e => e.eval env == 0
  return t.table.length ≥ 3 && vacant < honest.size && ops.lookups.isEmpty && ops.interactions.isEmpty &&
    checks honest && checks (honest.setIfInBounds vacant 77) && !checks (honest.setIfInBounds (start + 1) 0) &&
    !checks (honest.setIfInBounds first (pc + 1)) && !checks (honest.setIfInBounds counter (mult + 1)) &&
    (SlotEnsemble.circuit? ens #v[UInt64.size + 1]).isNone

example : slotCircuitChecks = true := by native_decide

/-- Run the compiled channel registry on the production ROM. Recomputing all
prefix witnesses cannot repair a forged multiplicity at the unit-factor challenge. -/
private def slotScanChecks : Bool := Id.run do
  let ens := ensemble image 3
  let caps : Vector Nat ens.tables.length := #v[33]
  let .ok w := generate image requests | return false
  let [t] := w.tables | return false
  let cells : Vector SP1Field (SlotEnsemble.width ens caps) := ⟨_, SlotEnsemble.assignment_size w caps⟩
  let count := size (Requests 3) + 33 + size t.component.Input - 1
  let some mult := cells[count]? | return false
  let r : Fin (challengeWidth ens) → SP1Field := fun i => if i.val = 0 then 1 else 0
  let c := SlotEnsemble.roundScan ens caps
  let inputType := ProvablePair (ProvablePair (fields (challengeWidth ens)) (fields (SlotEnsemble.width ens caps)))
    (FormalAssertion.registryInputs (SlotEnsemble.channelPrefixes ens caps) ens.channels.attach).type
  let program := c.main (varFromOffset inputType 0)
  let pack (a : Vector SP1Field (SlotEnsemble.width ens caps)) :=
    (toElements (M := inputType)
      ((Vector.ofFn r, a), SlotEnsemble.roundPrefixes ens caps a r)).toArray
  let input := pack cells
  let constraints := (program.operations input.size).constraints
  let checks (a : Array SP1Field) :=
    let env := Environment.fromArray (program.witgen (.empty _) (.empty _) a) (.empty _)
    constraints.all fun e => e.eval env == 0
  let firstPrefix := challengeWidth ens + cells.size
  return firstPrefix < input.size && checks input && !checks (input.setIfInBounds firstPrefix 1) &&
    !checks (pack (cells.setIfInBounds count (mult + 1)))

example : slotScanChecks = true := by native_decide

/-- Active, unused and empty providers all use the built-in Rust emitter. -/
@[expose] def rustExports : List (String × Except String String) :=
  [("program_fixed.rs", Backends.Plonky3.Print.ensembleToRust
      (ComponentExport.fixture (ensemble image 3)) 8),
   ("program_unused.rs", Backends.Plonky3.Print.ensembleToRust
      (ComponentExport.fixture (ensemble image 0)) 8),
   ("program_empty.rs", Backends.Plonky3.Print.ensembleToRust
      (ComponentExport.fixture (ensemble emptyImage 0)) 8),
   ("program_sparse.rs", Backends.Plonky3.Print.ensembleToRust
      (ComponentExport.fixture (ensemble sparseImage 4)) 8)]

end SP1CleanTest.Core.ProgramExport
