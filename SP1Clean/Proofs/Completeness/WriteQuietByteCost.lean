import SP1Clean.Proofs.Completeness.WriteQuietOpeningTable
import SP1Clean.Math.SP1Field
import ToClean.Air.DemandHeightInterval
import ToClean.Air.Footprint
import ToClean.Circuit.EmptyChannelInterface

/-! # Physical Byte cost of an untouched WRITE opening

Opening one interval compares four unsigned words and computes the successor rank
with a four-limb addition. The Byte channel pays this cost once per padded opening.
-/

namespace SP1Clean.WriteProbe.QuietOpening

open Circuit Air.Flat Semantics Channels
open scoped Classical

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

private theorem range_bytes (r : Var QuietRange.Inputs (ZMod p)) (n : ℕ) :
    ((QuietRange.main r).operations n).interactions.map (·.channel) = List.replicate 8 byteChannel.toRaw := by
  have word (i : Var Word (ZMod p)) (off : ℕ) :
      ((WordRangeCheck.circuit.main i).operations off).interactions = [] :=
    WordRangeCheck.circuit.base.interactions_eq_nil_of_channels_eq_nil rfl i off
  have address (i : Var AddressOrder.Inputs (ZMod p)) (off : ℕ) :
      ((AddressOrder.circuit.main i).operations off).interactions = [] :=
    AddressOrder.circuit.base.interactions_eq_nil_of_channels_eq_nil rfl i off
  simp only [QuietRange.main,FormalAssertion.toSubcircuit_interactions,FormalCircuit.toSubcircuit_interactions,
    word,address,MemoryRank.circuit,MemoryRank.main,
    AddOperation.circuit,AddOperation.main,LtOperationUnsigned.orderCircuit,LtOperationUnsigned.orderMain,
    LtOperationUnsigned.compareCircuit,LtOperationUnsigned.compareMain,LtOperationUnsigned.circuit,LtOperationUnsigned.main,
    U16CompareOperation.circuit,U16CompareOperation.main,Gadgets.Equality.circuit,Gadgets.Equality.main,
    List.map_cons,List.map_nil,List.nil_append,List.append_nil,List.ofFn_succ,List.ofFn_zero,circuit_norm]
  rfl

/-- The exact private and Byte channel occurrences of a guarded physical opening row. -/
theorem physical_channels (memory : ByteMemory) :
    (component (p := p) memory).operations.interactions.map (·.channel) =
      [(source memory).channel.toRaw,OrderedMemoryGap.channel.toRaw] ++ List.replicate 8 byteChannel.toRaw ++ [versionChannel.toRaw] := by
  rw [Component.interactions_eq]
  change (((Guarded.main (circuit memory) (guardSupported memory) (varFromOffset RowInput 0)).operations (size RowInput)).interactions.map _) = _
  rw [Guarded.main_interactions,List.map_map]
  change (((main memory _).operations _).interactions.map (·.channel)) = _
  rw [main_interactions,List.map_append,List.map_append,range_bytes]
  rfl

/-- Count every Byte occurrence, including disabled rows, directly on the generated table. -/
theorem byte_cost (memory : ByteMemory) (rows : List (Inputs (ZMod p))) (data : ProverData (ZMod p)) (height) :
    ((table memory rows data height).interactionsWith byteChannel.toRaw).length = WitnessGeneration.demandHeight rows.length * 8 := by
  rw [Table.interactionsWith_length]
  have width : (component (p := p) memory).channelWidth byteChannel.toRaw = 8 := by
    let byte := byteChannel (p := p) |>.toRaw
    have ne {a b : RawChannel (ZMod p)} (h : a.arity ≠ b.arity) : a ≠ b := fun eq => h (congrArg RawChannel.arity eq)
    have fixed : (source memory).channel.toRaw ≠ byte := ne (of_decide_eq_true rfl)
    have gap : OrderedMemoryGap.channel.toRaw ≠ byte := ne (of_decide_eq_true rfl)
    have version : versionChannel.toRaw ≠ byte := ne (of_decide_eq_true rfl)
    have count : ((component memory).operations.interactions.map (·.channel)).countP (fun c => decide (c = byte)) = _ := congrArg (List.countP (fun c => decide (c = byteChannel.toRaw))) (physical_channels (p := p) memory)
    rw [List.countP_map] at count
    rw [Component.channelWidth,Operations.interactionsWith,← List.countP_eq_length_filter]
    apply count.trans
    simp [byte,fixed,gap,version] at *
  change (table memory rows data height).length * (component memory).channelWidth byteChannel.toRaw = _
  rw [width]
  exact congrArg (· * 8) ((List.length_map ..).trans (WitnessGeneration.guardedRows_length rows))

/-- Exact fit threshold for this table's own contribution to the shared Byte ledger.
The complete assembly also pays every other component on the channel. -/
theorem byte_fit_iff (memory : ByteMemory) (rows : List (Inputs (ZMod SP1Prime)))
    (data : ProverData (ZMod SP1Prime)) (height) :
    ((table memory rows data height).interactionsWith byteChannel.toRaw).length < SP1Prime ↔ rows.length ≤ 2^27 := by
  rw [byte_cost]
  constructor
  · intro fits
    by_contra! large
    obtain ⟨e,size⟩ := WitnessGeneration.demandHeight_power (show rows.length ≠ 0 by omega)
    have lt := large.trans_le (WitnessGeneration.demandHeight_bounds rows.length).1
    rw [size,Nat.pow_lt_pow_iff_right (by decide)] at lt
    have floor : 2^28 ≤ 2^e := Nat.pow_le_pow_right (by decide) lt
    rw [size] at fits
    change 2^e * 8 < 2130706433 at fits
    omega
  · intro small
    exact (Nat.mul_le_mul_right 8 (WitnessGeneration.demandHeight_le_pow small)).trans_lt (by decide)

end SP1Clean.WriteProbe.QuietOpening
