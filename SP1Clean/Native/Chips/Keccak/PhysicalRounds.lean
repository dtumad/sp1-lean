module

public import SP1Clean.Native.Chips.Keccak.Tables
import ToClean.Air.MessageFilter
import ToClean.Air.GuardedDemandTable

/-! # Keccak permutation soundness on raw field cells

Clean reads each physical row from a field environment, with both gated interactions
retained. The two controller messages fix a single call's endpoints on the local channel.
-/

public section

open Clean hiding Table

namespace SP1Clean.Native.Keccak.Permute
open Air.Flat Circuit Specs.Keccak256
variable {p : ℕ} [Fact p.Prime] [large : Fact (2 ^ 24 < p)]
local instance : Fact (2 ^ 16 < p) := ⟨by have := large.out; omega⟩

private theorem row_interactions (v : Var Inputs (F p)) (offset : ℕ) :
    ((main v).operations offset).interactions =
      [(channel.pulledIf v.isReal (incoming v)).toRaw, (channel.pushedIf v.isReal (outgoing v)).toRaw] := by
  simp only [main, circuit_norm, FormalAssertion.toSubcircuit_interactions, Round.circuit, Round.main,
    Theta.interactions_eq, RhoPiChi.interactions_eq, Flags.circuit, Flags.main, Iota.circuit, Iota.main,
    Gadgets.PackLimbs.interactions_eq, Gadgets.Equality.main]

omit large in
private theorem eval_incoming (v : Var Inputs (F p)) (env : Environment (F p)) :
    eval env (incoming v) = incoming (eval env v) := by
  cases v
  simp only [incoming, circuit_norm]

omit large in
private theorem eval_outgoing (v : Var Inputs (F p)) (env : Environment (F p)) :
    eval env (outgoing v) = outgoing (eval env v) := by
  rcases v with ⟨⟨⟩, high, low, addr, index, live⟩
  simp only [outgoing, circuit_norm, output]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  split <;> simp

/-- A row satisfying the flat component's polynomial constraints obeys the full round contract. -/
theorem spec_of_cells {env : Environment (F p)} (checked : component.operations.ConstraintsHold env) :
    Spec (component.rowInput env) := by
  apply (component.weakSoundness (env := env) trivial checked ?_).1
  intro i hi
  rw [Component.interactions_eq] at hi
  change i ∈ ((main (varFromOffset Inputs 0)).operations (size Inputs)).interactions at hi
  rw [row_interactions] at hi
  rcases List.mem_cons.mp hi with rfl | tail
  · simp [circuit_norm, channel]
  · obtain rfl := List.mem_singleton.mp tail
    simp [circuit_norm, channel]

/-- Clean's evaluated ledger of one raw row, retaining both physical messages on padding. -/
theorem ledger_of_cells (env : Environment (F p)) :
    component.operations.interactionValuesWith channel.toRaw env =
      let r := component.rowInput env
      [channel.pulledIfValue r.isReal (incoming r), channel.pushedIfValue r.isReal (outgoing r)] := by
  rw [Operations.interactionValuesWith, Component.interactionsWith_eq]
  change ((((main (varFromOffset Inputs 0)).operations (size Inputs)).interactionsWith channel.toRaw).map _) = _
  let v := varFromOffset Inputs (F := F p) 0
  have evalGate : eval env v.isReal = (eval env v).isReal := by
    generalize v = w
    cases w
    simp only [circuit_norm]
  change (((main v).operations (size Inputs)).interactionsWith channel.toRaw).map _ = _
  simp only [Operations.interactionsWith, row_interactions, ChannelInteraction.toRaw_channel, List.filter_cons,
    decide_true, ite_true, List.filter_nil, List.map_cons, List.map_nil, Channel.eval_pulledIf, Channel.eval_pushedIf,
    eval_incoming, eval_outgoing, evalGate, v, eval_varFromOffset_valueFromOffset]
  rfl

private def transfers (r : Inputs (F p)) : List (Interaction (F p)) :=
  [channel.pulledIfValue r.isReal (incoming r), channel.pushedIfValue r.isReal (outgoing r)]

/-- The two controller endpoints followed by the actual interactions of the raw Clean table. -/
@[expose] noncomputable def physicalLedger (t : Table (F p)) (start stop : Message (F p)) : List (Interaction (F p)) :=
  [channel.pushedValue start, channel.pulledValue stop] ++ t.interactionsWith channel.toRaw

/-- The local verifier checks the component, all its rows and the full signed channel ledger. -/
@[expose] def Accepts (t : Table (F p)) (start stop : Message (F p)) : Prop :=
  t.component = component ∧ t.Constraints ∧
    let ledger := physicalLedger t start stop
    (Balance.logUp (F := F p)).fits ledger.length ∧ LogUpBalanced ledger

/-- Arbitrary raw field rows accepted at the controller's two endpoints implement Keccak-f. -/
theorem raw_sound (t : Table (F p)) {initial result : Lanes} {hi lo : F p} {ptr : Vector (F p) 3}
    (accepted : Accepts t (endpoint hi lo ptr 0 initial) (endpoint hi lo ptr 24 result)) :
    result = Semantics.Keccak.permute initial := by
  obtain ⟨installed, checked, fit, balance⟩ := accepted
  let read : Array (F p) → Inputs (F p) := fun cells => (component (p := p)).rowInput (t.environment cells)
  let rows : List (Inputs (F p)) := t.table.map read
  have valid : ∀ r ∈ rows, Spec r := by
    intro r inside
    obtain ⟨cells, mem, rfl⟩ := List.mem_map.mp inside
    exact spec_of_cells (installed ▸ checked cells mem)
  have emitted : t.interactionsWith channel.toRaw = rows.flatMap transfers := by
    simp only [Table.interactionsWith, rows, List.flatMap_map]
    apply List.flatMap_congr
    intro cells _
    rw [installed]
    exact ledger_of_cells _
  have same (a b : Message (F p)) : physicalLedger t a b = callLedger a b rows := by
    rw [physicalLedger, emitted]
    rfl
  rw [same, callLedger_length (p := p) _ _ rows] at fit
  rw [same] at balance
  exact logUp_sound rows valid fit balance

/-- Construct a power-of-two physical table with 24 genuine rounds and eight inactive rows. -/
theorem raw_complete (initial : Lanes) (hi lo : F p) (ptr : Vector (F p) 3) (data : ProverData (F p)) :
    ∃ t : Table (F p), t.table.length = 32 ∧
      Accepts t (endpoint hi lo ptr 0 initial) (endpoint hi lo ptr 24 (Semantics.Keccak.permute initial)) := by
  let live := List.ofFn (chain initial hi lo ptr)
  let pad := row (p := p) (fun _ _ => 0) (fun _ _ => 0) 0 0 0 #v[0, 0, 0] false
  let rows := live ++ List.replicate 8 pad
  have len : rows.length = 32 := by simp [rows, live]
  have tab := table_complete initial hi lo ptr
  have valid : ∀ r ∈ rows, Spec r := by
    intro r mem
    rcases List.mem_append.mp mem with yes | padding
    · exact tab.1 r yes
    · obtain rfl := List.eq_of_mem_replicate padding
      exact row_spec ..
  have bound : rows.length ≤ UInt64.size := by rw [len]; decide
  let t := Table.ofInputs component rows data bound (fun _ => trivial)
  have checked := (Table.ofInputs_valid component rows data bound (fun _ => trivial) valid).1
  have emit := Table.ofInputs_ledger component rows data bound (fun _ => trivial) channel.toRaw transfers ledger_of_cells
  have same (a b : Message (F p)) : physicalLedger t a b = callLedger a b rows := by
    unfold physicalLedger
    rw [show t.interactionsWith channel.toRaw = rows.flatMap transfers from emit]
    rfl
  refine ⟨t, (Table.ofInputs_length ..).trans len, rfl, checked, ?_, ?_⟩
  · rw [same, callLedger_length, len]
    apply decide_eq_true
    simp only [ComputableRingChar.char_eq, ZMod.ringChar_zmod_n]
    have := large.out
    omega
  · rw [same]
    obtain ⟨_, paid⟩ := logUp_complete initial hi lo ptr
    change LogUpBalanced (_ ++ rows.flatMap transfers)
    simp only [rows, List.flatMap_append, ← List.append_assoc]
    intro msg
    rw [balanceOf_append]
    have honest : balanceOf ([channel.pushedValue (endpoint hi lo ptr 0 initial),
        channel.pulledValue (endpoint hi lo ptr 24 (Semantics.Keccak.permute initial))] ++ live.flatMap transfers) msg = 0 :=
      paid msg
    rw [honest, zero_add]
    have off : pad.isReal = 0 := rfl
    have zero : balanceOf (transfers pad) msg = 0 := by
      simp [transfers, balanceOf_cons, Interaction.signedMult, Channel.pulledIfValue, Channel.pushedIfValue, off]
      rfl
    suffices ∀ n : ℕ, balanceOf ((List.replicate n pad).flatMap transfers) msg = 0 from this 8
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.flatMap_cons, balanceOf_append, zero, ih, add_zero]

/-- Existence of an accepted power-of-two raw table is equivalent to the exact semantic result. -/
theorem raw_iff (initial result : Lanes) (hi lo : F p) (ptr : Vector (F p) 3) :
    (∃ t : Table (F p), t.table.length = 32 ∧ Accepts t (endpoint hi lo ptr 0 initial)
      (endpoint hi lo ptr 24 result)) ↔ result = Semantics.Keccak.permute initial := by
  constructor
  · rintro ⟨t, _, accepted⟩
    exact raw_sound t accepted
  · rintro rfl
    exact raw_complete initial hi lo ptr (.empty _)

end SP1Clean.Native.Keccak.Permute
