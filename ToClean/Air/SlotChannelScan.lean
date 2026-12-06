module

public import ToClean.Air.ChannelScan
public import ToClean.Air.SlotEnsemble

/-! # Fixed-ledger channel challenges for a flat ensemble

The challenge circuit derives its messages from the same physical assignment as
the exact verifier. At a valid opening of the table blocks and header, its formal
balance polynomial vanishes exactly when the native witness balances this channel.
-/

@[expose] public section

namespace Air.Flat.SlotEnsemble
open LogUpCircuit

variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]

/-- All verifier and table slots for one registered channel, in physical order. -/
def channelSlots (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) (ch : RawChannel F) :=
  (ledger ens caps).filter (fun i => i.channel.name == ch.name)

/-- Install one challenge check over the public capacity layout. All ledger
coordinates use the same private cells as the original exact channel assertion. -/
def channelScan (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) (ch : RawChannel F)
    (registered : ch ∈ ens.channels) :=
  ChannelWiring.scan (width ens caps) ch.arity (channelSlots ens caps ch) (channel_shape ens caps ch registered)

/-- The polynomial of an opened physical assignment characterizes per-message balance
of precisely the occupied native rows, with the original verifier interactions. -/
theorem channelPolynomial_iff (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
    (cells : Vector F (width ens caps)) (w : EnsembleWitness ens) (ch : RawChannel F) (registered : ch ∈ ens.channels) :
    let env := Environment.fromArray cells.toArray (.empty F)
    eval env (varFromOffset (fields (size P)) 0 : Var (fields (size P)) F) = toElements w.publicInput →
    rows ens caps env = w.tables.map Table.table → (∀ b ∈ blocks ens caps, b.Checked env) →
    (Fingerprint.polynomial (ChannelWiring.inputValues (channelSlots ens caps ch)
      (channel_shape ens caps ch registered) cells) = 0 ↔ LogUpBalanced (w.interactionsWith ch)) := by
  intro env header opened checked
  refine (Fingerprint.polynomial_eq_zero_iff _).trans ((ChannelWiring.balanced_inputValues
    (channelSlots ens caps ch) (channel_shape ens caps ch registered) cells).trans ?_)
  apply forall_congr'
  intro key
  have same := balance_witness ens caps env w header opened checked ch registered key
  simp only [List.filter_map, Function.comp_def, AbstractInteraction.eval_channel] at same
  exact ⟨same.symm.trans, same.trans⟩

end Air.Flat.SlotEnsemble
