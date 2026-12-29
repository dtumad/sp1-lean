module

public import SP1Clean.Native.Operations.CumulativeBudget
public import ToClean.Air.FixedPrefix
public import ToClean.Air.HintIndex
public import ToClean.Air.StaticProvider
public import ToClean.Air.VerifierChannel

/-! # Native tables for shared cumulative resource accounting

One demand table receives each clocked charge and advances the corresponding natural
accumulator. A fixed registry supplies one origin and one bounded terminal per resource.
Its row index fixes the resource key and its public ceiling. Both tables use Clean's
ordinary generation modes, including a single generator-owned count per terminal.
-/

public section

open Clean

namespace SP1Clean.CumulativeBudget
open Circuit Air.Flat WitnessGeneration

/-- A resource key paired with a three-limb quantity. -/
abbrev KeyAmount := ProvablePair field (fields 3)
/-- A resource key and source clock paired with the amount charged. -/
abbrev Charge := ProvablePair KeyAmount (fields 3)

/-- The two resource-wide channels and the components answering their demand. -/
structure Names where
  /-- Name shared by the charge channel and its addition component. -/
  charges : String
  /-- Name shared by the running-total channel and its terminal component. -/
  totals : String
deriving DecidableEq

/-- Reserve both names against every prior entry and against each other. -/
@[expose] def Names.fresh (prior : List String) : Names :=
  let charges := VerifierChannel.freshName "sp1.native.resource.charges" prior
  ⟨charges,VerifierChannel.freshName "sp1.native.resource.totals" (charges :: prior)⟩

theorem Names.fresh_names (prior : List String) :
    (Names.fresh prior).charges ∉ prior ∧ (Names.fresh prior).totals ∉ prior ∧ (Names.fresh prior).totals ≠ (Names.fresh prior).charges := by
  have a := VerifierChannel.freshName_not_mem "sp1.native.resource.charges" prior
  have b := VerifierChannel.freshName_not_mem "sp1.native.resource.totals" ((Names.fresh prior).charges :: prior)
  exact ⟨a,fun member => b (List.mem_cons_of_mem _ member),fun eq => b (List.mem_cons.mpr (Or.inl eq))⟩

/-- The source clock distinguishes repeated charges of the same amount. -/
@[expose] def chargeChannel {p : ℕ} (names : Names) : Channel (ZMod p) Charge where
  name := names.charges
  Guarantees _ _ := True

/-- Shared unsigned running totals indexed by their resource key. -/
@[expose] def stateChannel {p : ℕ} (names : Names) : Channel (ZMod p) KeyAmount where
  name := names.totals
  Guarantees _ _ := True

/-- An actual occurrence advances its resource's total by the authenticated charge. -/
structure Addition (F : Type) where
  /-- Resource whose running total this row advances. -/
  key : F
  /-- Clock cells of the source row that issued the charge, in that resource’s encoding. -/
  clock : fields 3 F
  /-- Previous total, charge and next total with witnesses for limb addition. -/
  sum : AddressSum.Inputs F
  /-- Activity bit for the charge and both state occurrences. -/
  active : F
deriving ProvableStruct
provable_struct_eval_lemmas Addition

/-- Charge consumed by an enabled addition row. -/
@[expose] def Addition.receipt {T : Type} (r : Addition T) : Charge T := ((r.key,r.clock),r.sum.right)
/-- Keyed total consumed immediately before the addition. -/
@[expose] def Addition.prior {T : Type} (r : Addition T) : KeyAmount T := (r.key,r.sum.left)
/-- Keyed total published immediately after the addition. -/
@[expose] def Addition.next {T : Type} (r : Addition T) : KeyAmount T := (r.key,r.sum.result)

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] (names : Names)

/-- Constrain the unsigned sum and connect its operands to the charge and state channels. -/
@[expose] def additionMain (r : Var Addition (ZMod p)) : Circuit (ZMod p) Unit := do
  assertBool r.active
  assertion AddressSum.circuit r.sum
  (chargeChannel names).pullIf r.active r.receipt
  (stateChannel names).pullIf r.active r.prior
  (stateChannel names).pushIf r.active r.next

instance additionElaborated : ElaboratedCircuit (ZMod p) Addition unit (additionMain names) := by elaborate_circuit

/-- The native row checks its gating bit and a nonwrapping unsigned sum even on padding. -/
@[expose] def additionCircuit : GeneralFormalCircuit (ZMod p) Addition unit where
  name := names.charges
  main := additionMain names
  elaborated := additionElaborated names
  Spec r _ _ := IsBool r.active ∧ AddressSum.Spec r.sum
  ProverAssumptions r _ _ := IsBool r.active ∧ AddressSum.Spec r.sum
  channelsWithRequirements := [(chargeChannel names).toRaw,(stateChannel names).toRaw]
  soundness := by
    circuit_proof_start [additionMain,AddressSum.circuit,chargeChannel,stateChannel]
    tauto
  completeness := by
    circuit_proof_start [additionMain,AddressSum.circuit,chargeChannel,stateChannel]
    tauto

/-- Demand on an authentic resource and ECALL clock selects the complete checked row.
Private inputs cannot redirect a charge, even if the amount occurs at other clocks. -/
@[expose] def additionComponent : Component (ZMod p) where
  circuit := additionCircuit names
  generation := Witgen.HintIndex.unitDemandKeys names.charges (chargeChannel names) .push
    (fun m => [m.1.1.val,m.1.2[0].val,m.1.2[1].val,m.1.2[2].val]) Addition.receipt Addition.active

/-- Fixed resource key and ceiling, followed by the final total and its multiplicity. -/
abbrev Terminal := ProvablePair KeyAmount (ProvablePair (fields 3) field)

/-- Start a resource at zero and close it at a total bounded by its public ceiling. -/
@[expose] def terminalMain (r : Var Terminal (ZMod p)) : Circuit (ZMod p) Unit := do
  assertZero (r.2.2-1)
  assertion WordRangeCheck.circuit (Address.asWord r.1.2)
  assertion WordRangeCheck.circuit (Address.asWord r.2.1)
  assertion AddressOrder.circuit ⟨r.2.1,r.1.2⟩
  (stateChannel names).push (r.1.1,const (Address.ofNat 0))
  (stateChannel names).pullIf r.2.2 (r.1.1,r.2.1)

instance terminalElaborated : ElaboratedCircuit (ZMod p) Terminal unit (terminalMain names) := by elaborate_circuit

/-- Local meaning of a terminal whose key and public ceiling are fixed by its physical row. -/
@[expose] def TerminalValid (r : Terminal (ZMod p)) : Prop :=
  r.2.2 = 1 ∧ Address.Bounded r.1.2 ∧ Address.Bounded r.2.1 ∧ Address.toNat r.2.1 ≤ Address.toNat r.1.2

omit [Fact (2^17 < p)] in
private theorem eval_word (env : Environment (ZMod p)) (a : fields 3 (Expression (ZMod p))) :
    eval env (Address.asWord a) = Address.asWord (eval env a) := by simp only [Address.asWord,circuit_norm]

/-- Bundled circuit checking the inclusive ceiling and unit terminal multiplicity. -/
@[expose] def terminalCircuit : GeneralFormalCircuit (ZMod p) Terminal unit where
  name := names.totals
  main := terminalMain names
  elaborated := terminalElaborated names
  computableWitnesses := by computable_witnesses [Address.asWord]
  Spec r _ _ := TerminalValid r
  ProverAssumptions r _ _ := TerminalValid r
  channelsWithRequirements := [(stateChannel names).toRaw]
  soundness := by
    circuit_proof_start [terminalMain,WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,eval_word,
      AddressOrder.circuit,stateChannel]
    subst input
    obtain ⟨one,upper,last,le⟩ := h_holds
    have u := Address.bounded_of_isU64_asWord upper
    have l := Address.bounded_of_isU64_asWord last
    exact ⟨⟨sub_eq_zero.mp one,u,l,le ⟨l,u⟩⟩,Or.inr (sub_eq_zero.mp one)⟩
  completeness := by
    circuit_proof_start [terminalMain,WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,eval_word,
      AddressOrder.circuit,stateChannel]
    subst input
    simp only [TerminalValid,circuit_norm] at h_assumptions
    obtain ⟨one,u,l,le⟩ := h_assumptions
    exact ⟨sub_eq_zero.mpr one,Address.isU64_asWord u,Address.isU64_asWord l,⟨l,u⟩,le⟩

/-- Public key and saturated inclusive bound at each physical terminal ordinal. -/
@[expose] def registry {n : ℕ} (limits : Vector ℕ n) : Vector (KeyAmount (ZMod p)) n :=
  Vector.ofFn fun i => (i.val,ceiling limits[i.val])

/-- Verifier-fixed resource registry with separately hinted outgoing totals and the
generation-owned multiplicity for the claimed final state. -/
@[expose] def terminalMode {n : ℕ} (limits : Vector ℕ n) (fits : n < UInt64.size) : PreallocatedMode (ZMod p) Terminal := .shareIndex {
  channel := stateChannel names
  trigger := .push
  height := UInt64.ofNatLT n fits
  input i := fixedPrefix (Witgen.literalRow (registry limits) i)
    (privateWithMultiplicity (Private := fields 3) (Vector.ofFn fun j => .hintGet names.totals 3 i j))
  rowOf m := m.1.val }

/-- All hosted resource kinds share the same preprocessed terminal component. -/
@[expose] def terminalComponent {n : ℕ} (limits : Vector ℕ n) (fits : n < UInt64.size) : Component (ZMod p) where
  circuit := terminalCircuit names
  generation := .preallocated (terminalMode names limits fits)

omit [Fact (2^17 < p)] in
/-- On every possible assignment the fixed prefix gives the actual public key and ceiling. -/
theorem terminal_fixed {n : ℕ} (limits : Vector ℕ n) (fits : n < UInt64.size) (i : Fin n)
    (r : Terminal (ZMod p)) (fixed : (terminalMode names limits fits).FixedAt (UInt64.ofNat i.val) r) :
    r.1 = (registry limits)[i.val] := by
  exact (fixed.typed_prefix (row := Witgen.literalRow (registry limits) .idx) rfl).trans
    (Witgen.literalRow_evalRow _ fits i)

end SP1Clean.CumulativeBudget
