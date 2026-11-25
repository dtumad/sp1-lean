module

public import Clean.Air.FlatComponent
public import ToClean.Gadgets.BoundedNatural

/-! # A bounded total of weighted additions

Clean's ordinary lookup channels give a consumer a semantic guarantee for one request.
A scalar counter instead enforces one signed field equation between weighted additions
and a single total. Neither direction grants any per-message fact. Both directions carry
their actual weights into Clean's tally, so a preallocated row counts weighted updates.
-/

@[expose] public section

namespace Air.Flat.WeightedCounter
open Circuit WitnessGeneration

variable {p : ℕ} [Fact p.Prime] [Fact (2 < p)]

/-- Name and payload shape used by Clean's preallocated witness scheduler. -/
def address (F : Type) (name : String) : Channel F unit where
  name := name
  Guarantees _ _ := True

/-- A scalar addition channel has one empty payload and no local semantic requirements. -/
def channel (F : Type) (name : String) : RawChannel F where
  name := name
  arity := 0
  Guarantees _ _ _ := True
  Requirements _ _ _ _ := True

/-- A directed contribution to the physical sum, preserving the natural direction for
the witness tally. The global balance equation authenticates the total. -/
@[circuit_norm] def contribute {F : Type} [FiniteField F] (name : String)
    (direction : Channel.Direction) (mult : Expression F) : Circuit F Unit := fun _ =>
  ((), [.interact { channel := channel F name, direction, mult, msg := #v[] }])

instance {F : Type} [FiniteField F] {name : String} {direction : Channel.Direction} {mult : Expression F} :
    ExplicitCircuit (contribute name direction mult) where
  output _ := ()
  localLength _ := 0
  operations _ := [.interact { channel := channel F name, direction, mult, msg := #v[] }]
  channelsWithGuarantees _ := []
  channelsLawful := by
    intro offset
    simp [circuit_norm,contribute,Operations.ChannelsLawful,AbstractInteraction.Guarantees,channel]

/-- A single consumer subtracts the accumulated count and checks its natural bound. -/
def circuit (name : String) (limit : ℕ) : GeneralFormalCircuit (ZMod p) field unit where
  name := name
  main count := do
    assertion (Gadgets.BoundedNatural.circuit limit) count
    contribute name .pull count
  Spec count _ _ := count.val ≤ limit
  ProverAssumptions count _ _ := count.val ≤ limit
  channelsWithRequirements := [channel (ZMod p) name]
  soundness := by
    circuit_proof_start [channel]
    exact ⟨h_holds.1 trivial,Or.inr trivial,trivial⟩
  completeness := by
    circuit_proof_start [channel]
    exact ⟨⟨trivial,h_assumptions⟩,fun _ => trivial⟩

/-- The single physical row starts at zero and absorbs every outstanding addition. -/
def generation (F : Type) [FiniteField F] (name : String) : PreallocatedMode F field where
  channel := address F name
  trigger := .push
  height := 1
  input _ := pure .multiplicity
  rowOf _ := 0

/-- The native one-row counter, entirely populated by Clean's witness generation mode. -/
def component (name : String) (limit : ℕ) : Component (ZMod p) where
  circuit := circuit name limit
  generation := .preallocated (generation (ZMod p) name)

end Air.Flat.WeightedCounter
