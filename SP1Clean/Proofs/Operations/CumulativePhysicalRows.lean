module

public import SP1Clean.Native.Operations.CumulativeTables
import ToClean.Circuit.EmptyChannelInterface
import ToClean.Air.ChannelClosure

/-! # Reading physical occurrences of the shared cumulative tables

Recover the exact charged payloads, incoming and outgoing states, and locally checked
unsigned arithmetic from an arbitrary physical environment. Disabled rows retain their
signed zero occurrences in the raw inventories.
-/

public section

open Clean

namespace SP1Clean.CumulativeBudget
open Air.Flat Circuit
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] (names : Names)

private theorem addition_raw (r : Var Addition (ZMod p)) (n : ℕ) :
    ((additionMain names r).operations n).interactions =
      [(chargeChannel names).pulledIf r.active r.receipt |>.toRaw,
       (stateChannel names).pulledIf r.active r.prior |>.toRaw,
       (stateChannel names).pushedIf r.active r.next |>.toRaw] := by
  have quiet (s : Var AddressSum.Inputs (ZMod p)) (off : ℕ) :
      FlatOperation.interactions (AddressSum.circuit.toSubcircuit off s).ops.toFlat = [] := by
    rw [FormalAssertion.toSubcircuit_interactions]
    exact AddressSum.interactions _ _
  simp only [additionMain,circuit_norm,quiet,List.nil_append]
  rw [FormalAssertion.toSubcircuit_interactions]
  rfl

private theorem terminal_raw (r : Var Terminal (ZMod p)) (n : ℕ) :
    ((terminalMain names r).operations n).interactions =
      [((stateChannel names).pushed (r.1.1,const (Address.ofNat 0))).toRaw,
       ((stateChannel names).pulledIf r.2.2 (r.1.1,r.2.1)).toRaw] := by
  have word (x : Var Word (ZMod p)) (off : ℕ) : FlatOperation.interactions (WordRangeCheck.circuit.toSubcircuit off x).ops.toFlat = [] := by
    rw [FormalAssertion.toSubcircuit_interactions]
    exact WordRangeCheck.circuit.base.interactions_eq_nil_of_channels_eq_nil rfl x off
  have order (x : Var AddressOrder.Inputs (ZMod p)) (off : ℕ) :
      FlatOperation.interactions (AddressOrder.circuit.toSubcircuit off x).ops.toFlat = [] := by
    rw [FormalAssertion.toSubcircuit_interactions]
    apply AddressOrder.circuit.base.interactions_eq_nil_of_channels_eq_nil
    rfl
  simp only [terminalMain,circuit_norm,word,order,List.nil_append]

private theorem addition_values (env : Environment (ZMod p)) :
    let r := valueFromOffset Addition 0 env
    (additionComponent names).operations.interactionValues env =
      [(chargeChannel names).pulledIfValue r.active r.receipt,
       (stateChannel names).pulledIfValue r.active r.prior,(stateChannel names).pushedIfValue r.active r.next] := by
  let x := varFromOffset Addition (F := ZMod p) 0
  have raw := addition_raw names x (size Addition)
  have decode (r : Var Addition (ZMod p)) :
      eval env r.receipt = (eval env r).receipt ∧ eval env r.prior = (eval env r).prior ∧
        eval env r.next = (eval env r).next ∧ eval env r.active = (eval env r).active := by
    cases r
    simp only [Addition.receipt,Addition.prior,Addition.next,circuit_norm,and_self]
  obtain ⟨issued,prior,next,active⟩ := decode x
  rw [Operations.interactionValues,Component.interactions_eq]
  change List.map _ (((additionMain names x).operations (size Addition)).interactions) = _
  rw [raw]
  simp only [List.map_cons,List.map_nil,Channel.eval_pushedIf,Channel.eval_pulledIf,issued,prior,next,active,x,eval_varFromOffset_valueFromOffset]

private theorem terminal_values {n : ℕ} (limits : Vector ℕ n) (fits : n < UInt64.size) (env : Environment (ZMod p)) :
    let r := valueFromOffset Terminal 0 env
    (terminalComponent names limits fits).operations.interactionValues env =
      [(stateChannel names).pushedValue (r.1.1,Address.ofNat 0),(stateChannel names).pulledIfValue r.2.2 (r.1.1,r.2.1)] := by
  let x := varFromOffset Terminal (F := ZMod p) 0
  have raw := terminal_raw names x (size Terminal)
  have decode (r : Var Terminal (ZMod p)) :
      eval env (r.1.1,const (Address.ofNat (p := p) 0)) = ((eval env r).1.1,Address.ofNat (p := p) 0) ∧
      eval env (r.1.1,r.2.1) = ((eval env r).1.1,(eval env r).2.1) ∧ eval env r.2.2 = (eval env r).2.2 := by
    simp only [Terminal,KeyAmount,circuit_norm,Vector.map_id',and_self]
  obtain ⟨origin,finish,count⟩ := decode x
  rw [Operations.interactionValues,Component.interactions_eq]
  change List.map _ (((terminalMain names x).operations (size Terminal)).interactions) = _
  rw [raw]
  simp only [List.map_cons,List.map_nil,Channel.eval_pushed,Channel.eval_pulledIf,origin,finish,count,x,eval_varFromOffset_valueFromOffset]

omit [Fact (2^17 < p)] in
private theorem different (distinct : names.charges ≠ names.totals) :
    (chargeChannel (p := p) names).toRaw ≠ (stateChannel names).toRaw :=
  fun eq => distinct (congrArg RawChannel.name eq)

/-- Every physical addition consumes exactly the clocked charge it actually adds. -/
theorem addition_charge (distinct : names.charges ≠ names.totals) (env : Environment (ZMod p)) :
    let r := valueFromOffset Addition 0 env
    (additionComponent names).operations.interactionValuesWith (chargeChannel names).toRaw env =
      [(chargeChannel names).pulledIfValue r.active r.receipt] := by
  rw [Operations.interactionValuesWith_eq_filter,addition_values]
  simp [Channel.pulledIfValue,Channel.pushedIfValue,Ne.symm (different names distinct)]

/-- All physical additions consume their prior totals and return their checked results. -/
theorem addition_states (distinct : names.charges ≠ names.totals) (env : Environment (ZMod p)) :
    let r := valueFromOffset Addition 0 env
    (additionComponent names).operations.interactionValuesWith (stateChannel names).toRaw env =
      [(stateChannel names).pulledIfValue r.active r.prior,(stateChannel names).pushedIfValue r.active r.next] := by
  rw [Operations.interactionValuesWith_eq_filter,addition_values]
  simp [Channel.pulledIfValue,Channel.pushedIfValue,different names distinct]

/-- The fixed terminal publishes the zero origin and consumes its own claimed result. -/
theorem terminal_states {n : ℕ} (limits : Vector ℕ n) (fits : n < UInt64.size) (env : Environment (ZMod p)) :
    let r := valueFromOffset Terminal 0 env
    (terminalComponent names limits fits).operations.interactionValuesWith (stateChannel names).toRaw env =
      [(stateChannel names).pushedValue (r.1.1,Address.ofNat 0),(stateChannel names).pulledIfValue r.2.2 (r.1.1,r.2.1)] := by
  rw [Operations.interactionValuesWith_eq_filter,terminal_values]
  simp [Channel.pushedValue,Channel.pulledIfValue]

/-- The actual three-limb adder and activity bit are checked without any private guarantees. -/
theorem addition_checked (env : Environment (ZMod p)) (checked : (additionComponent names).operations.ConstraintsHold env) :
    let r := valueFromOffset Addition 0 env
    IsBool r.active ∧ AddressSum.Spec r.sum := by
  let c := additionComponent (p := p) names
  change c.Spec env
  exact (Component.weakSoundness (component := c) (env := env) trivial checked (by
    apply (Operations.guarantees_iff _ _ _ (c.inChannelsOrGuarantees env)).mpr
    intro ch member
    change ch ∈ [(chargeChannel names).toRaw,(stateChannel names).toRaw] at member
    rcases List.mem_cons.mp member with rfl | m
    · exact Operations.channelGuarantees_of_trivial _ (by simp [chargeChannel,Channel.toRaw]) _ _
    · obtain rfl := List.mem_singleton.mp m
      exact Operations.channelGuarantees_of_trivial _ (by simp [stateChannel,Channel.toRaw]) _ _)).1

attribute [local irreducible] valueFromOffset TerminalValid

/-- The claimed terminal fit is forced by its own comparison and its generator-owned count. -/
theorem terminal_checked {n : ℕ} (limits : Vector ℕ n) (fits : n < UInt64.size) (env : Environment (ZMod p))
    (checked : (terminalComponent names limits fits).operations.ConstraintsHold env) :
    TerminalValid (valueFromOffset Terminal 0 env) := by
  let c := terminalComponent (p := p) names limits fits
  change c.Spec env
  exact (Component.weakSoundness (component := c) (env := env) trivial checked (by
    apply (Operations.guarantees_iff _ _ _ (c.inChannelsOrGuarantees env)).mpr
    intro ch member
    change ch ∈ [(stateChannel names).toRaw] at member
    obtain rfl := List.mem_singleton.mp member
    exact Operations.channelGuarantees_of_trivial _ (by simp [stateChannel,Channel.toRaw]) _ _)).1

end SP1Clean.CumulativeBudget
