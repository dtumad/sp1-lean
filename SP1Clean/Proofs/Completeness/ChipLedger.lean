module

import SP1Clean.Soundness.TypedSelectors
import SP1Clean.Machine.Ledger.BalanceBridge
import SP1Clean.Soundness.EnsembleChannels
public import SP1Clean.Soundness.TypedState
public import SP1Clean.Proofs.Completeness.ClosureRealization
public import SP1Clean.Proofs.Completeness.PhysicalFootprint
public import SP1Clean.Proofs.Completeness.StateInventory

/-! # State and Memory handoffs for ordinary generated traces

The physical table inputs determine all StateBump, Halt and SyscallInstrs selectors.
Instruction selectors follow from well-formed events via the generated table constraints.
The remaining State obligation is agreement between the decoded rows and a chronological
history. Memory needs a separate regrouping by location. Every capacity check counts the
original ledger, including disabled interactions.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness

open SP1Clean.TraceGen
open SP1Clean.Channels (stateChannel memoryChannel)
open LookupAccessList

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

/-- Filtering by a declared bus's kind retains exactly that channel's evaluated occurrences. -/
theorem busLedger_eq_channelLedger (trace : SupportedCoreTraceWitness p)
    (channel : RawChannel (ZMod p)) (hchannel : channel ∈ (sp1Ensemble (p := p)).channels)
    (K : InteractionKind) (hkind : kindOf channel.name = K) :
    trace.fullLedger.filter (fun a => a.1 = K) =
      (trace.witness.interactionsWith channel).map Interaction.toAccess := by
  rw [trace.fullLedger_eq_witness_interactions]
  exact (witness_channelLedger_eq_filter_kind trace.witness channel hchannel K hkind).symm

/-- The State instance. -/
theorem stateLedger_eq_channelLedger (trace : SupportedCoreTraceWitness p) :
    trace.stateLedger =
      (trace.witness.interactionsWith (stateChannel (p := p)).toRaw).map Interaction.toAccess :=
  busLedger_eq_channelLedger trace _ (by simp [sp1Ensemble_channels]) InteractionKind.State rfl

/-- The Memory projection retains the channel's complete evaluated occurrence list. -/
theorem memoryLedger_eq_channelLedger (trace : SupportedCoreTraceWitness p) :
    trace.memoryLedger =
      (trace.witness.interactionsWith (Channels.memoryChannel (p := p)).toRaw).map
        Interaction.toAccess :=
  busLedger_eq_channelLedger trace _ (by simp [sp1Ensemble_channels]) InteractionKind.Memory rfl

namespace SupportedCoreTraceWitness

variable (trace : SupportedCoreTraceWitness p)

/-- Installing the common evaluation data preserves each generated provider's input prefix. -/
theorem providerTable_inputs (id : ProviderTableId) (evaluation : ProverData (ZMod p)) :
    (trace.providerTableFor id).table.map (fun row =>
      (Soundness.providerTableFor (p := p) id).rowInput (Environment.fromArray row evaluation)) =
        trace.providerInputsFor id := by
  unfold providerTableFor
  exact Air.Flat.Table.build_inputs ..

/-- The ordinary generator creates one real StateBump row per refresh and no padding. -/
theorem stateBumpRows_active :
    ∀ row ∈ (stateBumpTable trace.witness).table, (stateBumpRow trace.witness.data row).is_real = 1 := by
  have inputs : (stateBumpTable trace.witness).table.map (stateBumpRow trace.witness.data) =
      stateBumpTraceInputs (trace.providerOccurrences .stateBump) :=
    trace.providerTable_inputs .stateBump trace.witness.data
  intro row member
  have live := List.mem_map_of_mem (f := stateBumpRow trace.witness.data) member
  rw [inputs, stateBumpTraceInputs] at live
  obtain ⟨_, _, same⟩ := List.mem_map.mp live
  rw [← same]
  rfl

/-- The stable Halt position of an assembled witness is its generated table. -/
theorem haltTable_witness :
    (haltTable trace.witness).table = (trace.providerTableFor .halt).table := rfl

/-- The ordinary constructor has no Halt events and always emits its one disabled row. -/
theorem haltTablePadding :
    (haltTable trace.witness).table.length = 1 ∧
      ∀ row ∈ (haltTable trace.witness).table, (haltRow trace.witness.data row).is_real = 0 := by
  have inputs : (haltTable trace.witness).table.map (haltRow trace.witness.data) =
      [HaltChip.paddingInputs (p := p)] := by
    rw [trace.haltTable_witness]
    have same := trace.providerTable_inputs .halt trace.witness.data
    have empty : trace.providerOccurrences .halt = [] := by
      cases trace.providerOccurrences ProviderTableId.halt with
      | nil => rfl
      | cons event _ => exact event.elim
    rw [providerInputsFor, empty] at same
    exact same
  refine ⟨by simpa using congrArg List.length inputs, ?_⟩
  intro row member
  have disabled := List.mem_map_of_mem (f := haltRow trace.witness.data) member
  rw [inputs, List.mem_singleton] at disabled
  rw [disabled]
  rfl

/-- The ordinary trace contains no active Halt rows. -/
theorem realHaltRows_nil : realHaltRows trace.witness = [] := by
  rw [realHaltRows, List.filter_eq_nil_iff]
  intro row member
  simp only [decide_eq_true_eq, trace.haltTablePadding.2 row member]
  exact zero_ne_one

end SupportedCoreTraceWitness

/-- The ordinary trace contains no syscall rows. -/
theorem syscallInstrsTable_nil (trace : SupportedCoreTraceWitness p) :
    (syscallInstrsTable trace.witness).table = [] :=
  trace.witness_syscallTable_nil _ rfl

/-- Token posted by the public initial boundary. -/
@[expose] noncomputable def stateInitToken (trace : SupportedCoreTraceWitness p) : LookupKey :=
  msgToken stateChannel (initialBoundaryStateMessage trace.witness.publicInput)

/-- Token consumed by the public final boundary. -/
@[expose] noncomputable def stateFinalToken (trace : SupportedCoreTraceWitness p) : LookupKey :=
  msgToken stateChannel (finalBoundaryStateMessage trace.witness.publicInput)

/-- Ordered token pairs of the decoded, active instruction rows. -/
@[expose] noncomputable def stateInstrLinks (trace : SupportedCoreTraceWitness p) :
    List (LookupKey × LookupKey) :=
  (realDecodedInstructionRows trace.witness.data trace.witness.tables).map fun d =>
    (msgToken stateChannel (statePullMessage (d.toChipRow trace.witness.data)),
      msgToken stateChannel (statePushMessage (d.toChipRow trace.witness.data)))

/-- Ordered token pairs of the active StateBump rows. -/
@[expose] noncomputable def stateBumpLinks (trace : SupportedCoreTraceWitness p) :
    List (LookupKey × LookupKey) :=
  (realStateBumpRows trace.witness).map fun row =>
    (msgToken stateChannel (StateBumpChip.pulledMessage (stateBumpRow trace.witness.data row)),
      msgToken stateChannel (StateBumpChip.pushedMessage (stateBumpRow trace.witness.data row)))

/-- Exact decomposition of the active ledger, independent of any balance assumption. -/
theorem active_stateLedger_eq (trace : SupportedCoreTraceWitness p)
    (hbinary : ∀ d ∈ decodedInstructionRows (p := p) trace.witness.tables,
      (d.toChipRow trace.witness.data).is_real = 0 ∨
        (d.toChipRow trace.witness.data).is_real = 1) :
    active trace.stateLedger =
      ([accessAt (stateFinalToken trace) (-1), accessAt (stateInitToken trace) 1] ++
        (stateInstrLinks trace).flatMap fun l => linkAccesses l.1 l.2) ++
        ((stateBumpLinks trace).flatMap fun l => linkAccesses l.1 l.2) := by
  have hp : 2 < p := by have := Fact.out (p := 2 ^ 25 < p); omega
  have h1 : signedVal (1 : ZMod p) = 1 := by
    rw [signedVal_is_real hp (Or.inr rfl), ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    rfl
  have live (x : ZMod p) : signedVal x = 1 ↔ x = 1 := by
    constructor
    · intro one
      rw [← intCast_signedVal x, one, Int.cast_one]
    · rintro rfl
      exact h1
  have signed {x : ZMod p} (binary : x = 0 ∨ x = 1) :
      signedVal x = 0 ∨ signedVal x = 1 := by
    rcases binary with rfl | rfl
    · exact Or.inl (by simp [signedVal])
    · exact Or.inr h1
  have instructions := fun d hd => signed (hbinary d hd)
  have bumps := fun row member => signed (Or.inr (trace.stateBumpRows_active row member))
  have halts := fun row member => signed (Or.inl (trace.haltTablePadding.2 row member))
  rw [stateLedger_eq_channelLedger, ← Air.Flat.typedEnsembleInteractionsWith_raw,
    typedEnsembleStateInteractions_eq, syscallInstrsTable_nil trace]
  simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
    Air.Flat.TypedInteraction.pulledIfValue, Air.Flat.TypedInteraction.pushedIfValue,
    toAccess_pulledIfValue, toAccess_pushedIfValue, signedVal_neg hp, h1,
    List.flatMap_nil, List.append_nil, active_append]
  rw [active_flatMap_gatedPair _ _ _ _ instructions,
    active_flatMap_gatedPair _ _ _ _ bumps, active_flatMap_gatedPair _ _ _ _ halts]
  have noHalt := trace.realHaltRows_nil
  unfold realHaltRows at noHalt
  simp only [live, noHalt, stateInstrLinks, stateBumpLinks,
    realDecodedInstructionRows, realStateBumpRows, stateInitToken, stateFinalToken,
    initialBoundaryStateMessage, finalBoundaryStateMessage, List.flatMap_map,
    List.flatMap_nil, List.append_nil, active, List.filter_cons, multOf_accessAt, List.filter_nil]
  norm_num

/-- Physical tables group instructions by chip. A permutation to any chronological order
and its handoff chain suffice, including the identity permutation for an already ordered trace. -/
theorem stateLedger_perm_handoff_chronological (trace : SupportedCoreTraceWitness p)
    (hbinary : ∀ d ∈ decodedInstructionRows (p := p) trace.witness.tables,
      (d.toChipRow trace.witness.data).is_real = 0 ∨
        (d.toChipRow trace.witness.data).is_real = 1)
    (links : List (LookupKey × LookupKey))
    (hregroup : (stateInstrLinks trace ++ stateBumpLinks trace).Perm links)
    (hchain : IsHandoffChain (stateInitToken trace) links (stateFinalToken trace)) :
    (active trace.stateLedger).Perm
      (handoff (chainTokens (stateInitToken trace, links, stateFinalToken trace))) := by
  have linkLedgerPerm :
      ((stateInstrLinks trace ++ stateBumpLinks trace).flatMap
          fun link => linkAccesses link.1 link.2).Perm
        (links.flatMap fun link => linkAccesses link.1 link.2) :=
    hregroup.flatMap fun _ _ => List.Perm.refl _
  rw [active_stateLedger_eq trace hbinary, List.append_assoc,
    ← List.flatMap_append]
  refine (linkLedgerPerm.append_left _).trans ?_
  exact (List.Perm.swap _ _ _).trans (chainLedger_perm_handoff _ _ _ hchain)

/-- The decoded instruction links, refresh links and two public endpoints agree with the
field-free compiler projections. Agreement carries no balance or ordering assertion. -/
structure StateTraceAgreement (trace : SupportedCoreTraceWitness p)
    (events : List RoutedEvent) (initial final : StateRecord) : Prop where
  instruction : stateInstrLinks trace = physicalInstructionStateLinks (p := p) events
  bumps : stateBumpLinks trace = physicalStateBumpLinks (p := p) events
  initial : stateInitToken trace = initial.key (p := p)
  final : stateFinalToken trace = final.key (p := p)

/-- Agreement gives the explicit physical-to-chronological regrouping required by State balance. -/
theorem StateTraceAgreement.links_perm_chronological
    {trace : SupportedCoreTraceWitness p} {events : List RoutedEvent}
    {initial final : StateRecord} (agreement : StateTraceAgreement trace events initial final) :
    (stateInstrLinks trace ++ stateBumpLinks trace).Perm
      (chronologicalStateLinks (p := p) events) := by
  rw [agreement.instruction, agreement.bumps]
  exact physicalStateLinks_perm_chronological events

/-- Agreement plus field-free chronology closes the semantic State hand-off. -/
theorem StateTraceAgreement.isHandoffChain
    {trace : SupportedCoreTraceWitness p} {events : List RoutedEvent}
    {initial final : StateRecord} (agreement : StateTraceAgreement trace events initial final)
    (chronology : StateChronology initial events final) :
    IsHandoffChain (stateInitToken trace) (chronologicalStateLinks (p := p) events)
      (stateFinalToken trace) := by
  rw [agreement.initial, agreement.final]
  exact chronologicalStateLinks_isHandoffChain chronology

/-- The semantic chronology and a binary instruction selector suffice for the State handoff. -/
theorem StateTraceAgreement.ledger_perm_handoff
    {trace : SupportedCoreTraceWitness p} {events : List RoutedEvent}
    {initial final : StateRecord} (agreement : StateTraceAgreement trace events initial final)
    (hbinary : ∀ decoded ∈ decodedInstructionRows (p := p) trace.witness.tables,
      (decoded.toChipRow trace.witness.data).is_real = 0 ∨
        (decoded.toChipRow trace.witness.data).is_real = 1)
    (chronology : StateChronology initial events final) :
    (active trace.stateLedger).Perm
      (handoff (chainTokens (stateInitToken trace,
        chronologicalStateLinks (p := p) events, stateFinalToken trace))) :=
  stateLedger_perm_handoff_chronological trace hbinary _
    agreement.links_perm_chronological (agreement.isHandoffChain chronology)

/-- Regrouping every active Memory occurrence by location gives the complete handoff. -/
theorem memoryLedger_perm_handoff (trace : SupportedCoreTraceWitness p)
    (chains : List (LookupKey × List (LookupKey × LookupKey) × LookupKey))
    (hchains : ∀ chain ∈ chains, IsHandoffChain chain.1 chain.2.1 chain.2.2)
    (hregroup : (active trace.memoryLedger).Perm (chains.flatMap chainLedger)) :
    (active trace.memoryLedger).Perm (handoff (chains.flatMap chainTokens)) :=
  hregroup.trans (multiChainLedger_perm_handoff chains hchains)

private theorem balanced_of_handoff (trace : SupportedCoreTraceWitness p)
    (channel : RawChannel (ZMod p)) (member : channel ∈ (sp1Ensemble (p := p)).channels)
    (kind : InteractionKind) (named : kindOf channel.name = kind) (keys : List LookupKey)
    (perm : (active (trace.fullLedger.filter fun a => a.1 = kind)).Perm (handoff keys))
    (fits : trace.channelDemand channel < p) :
    BalancedInteractions (trace.witness.interactionsWith channel) := by
  rw [trace.channelDemand_eq, Air.Flat.EnsembleWitness.channelOccurrences_eq_length] at fits
  exact balancedInteractions_of_isConsistentBalanced _ _ channel
    (fun _ present => Air.Flat.EnsembleWitness.channel_eq_of_mem_interactionsWith present)
    (List.Perm.refl _) fits
    (trace.channelLedger_isConsistentBalanced_of_handoff channel member kind named keys perm)

/-- State balance follows from well-formed generated rows, agreement with a chronological
history and the exact, unfiltered channel count. -/
theorem StateTraceAgreement.balanced
    {trace : SupportedCoreTraceWitness p} {events : List RoutedEvent}
    {initial final : StateRecord} (agreement : StateTraceAgreement trace events initial final)
    (wf : trace.WellFormed) (chronology : StateChronology initial events final)
    (fits : trace.channelDemand stateChannel.toRaw < p) :
    BalancedInteractions (trace.witness.interactionsWith stateChannel.toRaw) :=
  balanced_of_handoff trace stateChannel.toRaw (by simp [sp1Ensemble_channels]) .State rfl _
    (agreement.ledger_perm_handoff
      (witness_decodedInstructionRows_selectorBinary trace.witness (trace.witness_constraints wf))
      chronology) fits

/-- The same count check gives Memory balance for explicitly supplied per-location chains. -/
theorem memoryLedger_balanced (trace : SupportedCoreTraceWitness p)
    (chains : List (LookupKey × List (LookupKey × LookupKey) × LookupKey))
    (hchains : ∀ chain ∈ chains, IsHandoffChain chain.1 chain.2.1 chain.2.2)
    (regroup : (active trace.memoryLedger).Perm (chains.flatMap chainLedger))
    (fits : trace.channelDemand memoryChannel.toRaw < p) :
    BalancedInteractions (trace.witness.interactionsWith memoryChannel.toRaw) :=
  balanced_of_handoff trace memoryChannel.toRaw (by simp [sp1Ensemble_channels]) .Memory rfl _
    (memoryLedger_perm_handoff trace chains hchains regroup) fits

end SP1Clean.Soundness
