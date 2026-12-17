module

public import Clean.Air.FlatComponent
public import ToClean.Gadgets.BoundedNatural
public import ToClean.Air.WeightedBalance

/-! # A bounded total of weighted additions

Clean's ordinary lookup channels give a consumer a semantic guarantee for one request.
A scalar counter instead enforces one signed field equation between weighted additions
and a single total. Neither direction grants any per-message fact. Both directions carry
their actual weights into Clean's tally, so a preallocated row counts weighted updates.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.WeightedCounter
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

/-- Symbolic scalar occurrence of a physical weight on the empty payload. -/
def symbolic {F : Type} (name : String) (direction : Channel.Direction) (mult : Expression F) :
    AbstractInteraction F := { channel := channel F name, direction, mult, msg := #v[] }

/-- A directed contribution to the physical sum, preserving the natural direction for
the witness tally. The global balance equation authenticates the total. -/
@[circuit_norm] def contribute {F : Type} [FiniteField F] (name : String)
    (direction : Channel.Direction) (mult : Expression F) : Circuit F Unit := fun _ =>
  ((), [.interact (symbolic name direction mult)])

instance {F : Type} [FiniteField F] {name : String} {direction : Channel.Direction} {mult : Expression F} :
    ExplicitCircuit (contribute name direction mult) where
  output _ := ()
  localLength _ := 0
  operations _ := [.interact (symbolic name direction mult)]
  channelsWithGuarantees _ := []
  channelsLawful := by
    intro offset
    simp [circuit_norm,contribute,Operations.ChannelsLawful,AbstractInteraction.Guarantees,channel,symbolic]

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
    circuit_proof_start [channel,symbolic]
    exact ⟨h_holds.1 trivial,Or.inr trivial,trivial⟩
  completeness := by
    circuit_proof_start [channel,symbolic]
    exact ⟨⟨trivial,h_assumptions⟩,fun _ => trivial⟩

/-- The single physical row starts at zero and absorbs every outstanding addition. -/
def generation (F : Type) (name : String) : PreallocatedMode F field where
  channel := address F name
  trigger := .push
  height := 1
  input _ := pure .multiplicity
  rowOf _ := 0

/-- Evaluated scalar occurrence in Clean's physical ledger. -/
def occurrence {F : Type} (name : String) (direction : Channel.Direction) (mult : F) : Interaction F where
  channel := channel F name
  msg := #[]
  same_size := rfl
  direction := direction
  mult := mult

/-- Evaluating a scalar contribution reads precisely its weight expression. -/
@[simp] theorem eval_symbolic {F : Type} [FiniteField F] (name : String) (direction : Channel.Direction)
    (mult : Expression F) (env : Environment F) :
    (symbolic name direction mult).eval env = occurrence name direction (env mult) := by
  simp [symbolic,occurrence,AbstractInteraction.eval,Vector.map]

/-- The native one-row counter, entirely populated by Clean's witness generation mode. -/
def component (name : String) (limit : ℕ) : Component (ZMod p) where
  circuit := circuit name limit
  generation := .preallocated (generation (ZMod p) name)

/-- A complete scalar ledger balances exactly when its single counter equals the sum
of all contributions, including repeated and zero-weight occurrences. -/
theorem balanced_iff {F : Type} [FiniteField F] (name : String) (counts : List F) (total : F) :
    LogUpBalanced (counts.map (occurrence name .push) ++ [occurrence name .pull total]) ↔
      counts.sum = total := by
  have sumAt (msg : Array F) :
      balanceOf (counts.map (occurrence name .push) ++ [occurrence name .pull total]) msg =
        if #[] = msg then counts.sum - total else 0 := by
    induction counts with
    | nil =>
      change balanceOf (occurrence name .pull total :: []) msg = _
      rw [balanceOf_cons]
      change (if #[] = msg then -total else 0) + 0 = _
      simp
    | cons head tail ih =>
      rw [List.map_cons,List.cons_append,balanceOf_cons,ih,List.sum_cons]
      by_cases same : #[] = msg <;> simp [occurrence,Interaction.signedMult,same]
      ring
  refine ⟨fun ok => sub_eq_zero.mp (by simpa only [sumAt,↓reduceIte] using ok #[]),?_⟩
  intro same msg
  simp only [sumAt,same,sub_self,ite_self]

omit [Fact (2 < p)] in
/-- The scalar budget protocol accepts exactly the admissible natural request counts.
Its physical size bound is on the original complete lookup ledger and the public limit
is an arbitrary natural, including zero or a number above the field characteristic. -/
theorem budget_iff (name : String) (bound : ℕ) {providers requests : List (Interaction (ZMod p))}
    (balanced : LogUpBalanced (providers ++ requests)) (fits : (providers ++ requests).length < p)
    (pulls : ∀ i ∈ requests, i.mult = 0 ∨ i.Pull) :
    (∃ total : ZMod p, total.val ≤ bound ∧
      LogUpBalanced ((providers.map fun i => occurrence name .push i.signedMult) ++ [occurrence name .pull total])) ↔
      LogUpBalanced.unitRequests requests ≤ bound := by
  have counts := balanced.natural_request_count fits pulls
  have eq (total : ZMod p) := balanced_iff name (providers.map Interaction.signedMult) total
  simp only [List.map_map,Function.comp_def] at eq
  constructor
  · rintro ⟨total,within,ledger⟩
    rwa [← (eq total).mp ledger, counts] at within
  · intro within
    exact ⟨_,counts ▸ within,(eq _).mpr rfl⟩

end Clean.Air.Flat.WeightedCounter
