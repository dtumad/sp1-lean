import SP1Clean.Native.Operations.WriteQuietOpening
import ToClean.Air.HintIndex
import ToClean.Air.FixedPrefix
import ToClean.Circuit.Guarded

/-! # Physical quiet word openings

Clean's demand scheduler counts repeated pulls of the same complete version on one
row. The two unit reads pay for its fixed word and its original ordered Memory edge.
Padding keeps the physical occurrences at zero weight.
-/

namespace SP1Clean.WriteProbe.QuietOpening

open Circuit Air.Flat Semantics

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

theorem range_channels :
    (QuietRange.circuit (p := p)).base.channels = List.replicate 8 Channels.byteChannel.toRaw := by rfl

/-- Clipping adds only Byte arithmetic between the two unit reads and the counted emission. -/
theorem main_interactions (memory : ByteMemory) (r : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main memory r).operations offset).interactions =
      [((source memory).channel.pulled ⟨r.1.source,1⟩).toRaw,
        (OrderedMemoryGap.channel.pulled (r.1.previous,r.1.current)).toRaw] ++
        ((QuietRange.main r.1).operations offset).interactions ++ [(versionChannel.emitted r.2 r.1.version).toRaw] := by
  simp only [main,circuit_norm,FormalAssertion.toSubcircuit_interactions]
  rfl

instance guardSupported (memory : ByteMemory) : Guarded.Supported (circuit (p := p) memory) where
  noLookups := by
    intro input offset
    rw [GeneralFormalCircuit.toSubcircuit_toFlat,Operations.lookups_toFlat]
    simp [circuit, main, QuietRange.circuit, QuietRange.main, AddressOrder.circuit,
      AddressOrder.main, WordRangeCheck.circuit, WordRangeCheck.main, MemoryRank.circuit, MemoryRank.main,
      AddOperation.circuit, AddOperation.main, LtOperationUnsigned.orderCircuit, LtOperationUnsigned.orderMain,
      LtOperationUnsigned.compareCircuit, LtOperationUnsigned.compareMain, LtOperationUnsigned.circuit,
      LtOperationUnsigned.main,U16CompareOperation.circuit,U16CompareOperation.main,
      Gadgets.IsZeroField.circuit, Gadgets.ToBits.rangeCheck, Gadgets.ToBits.toBits, Gadgets.ToBits.main,
      Gadgets.Equality.main,circuit_norm]
  channelsNeutral := by
    intro ch present
    change ch ∈ ([(source memory).channel.toRaw,OrderedMemoryGap.channel.toRaw] ++
      List.replicate 8 Channels.byteChannel.toRaw ++ [versionChannel.toRaw]) at present
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_replicate] at present
    rcases present with ((rfl | rfl) | ⟨_,rfl⟩) | rfl <;> infer_instance
  declared := by
    intro input offset interaction present direction
    rw [GeneralFormalCircuit.toSubcircuit_interactions] at present
    change interaction ∈ ((main memory input).operations offset).interactions at present
    rw [main_interactions] at present
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with ((rfl | rfl) | arithmetic) | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · have registered := QuietRange.circuit.base.channels_subset input.1 offset
        (List.mem_map_of_mem (f := AbstractInteraction.channel) arithmetic)
      change interaction.channel ∈ QuietRange.circuit.base.channels at registered
      rw [range_channels] at registered
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ registered)
    · contradiction

/-- The physical activity bit guards the counted version as well as both of its source reads. -/
abbrev RowInput := ProvablePair Inputs field

/-- Gate both reads and the counted version publication with the physical row activity bit. -/
def guarded (memory : ByteMemory) : GeneralFormalCircuit (ZMod p) RowInput unit :=
  Guarded.circuit (circuit memory) (guardSupported memory)

private def packed (a : Var (fields 3) (ZMod p)) : Witgen.U64Expr (ZMod p) :=
  a[0].val + a[1].val * 65536 + a[2].val * 4294967296

private def hint (v : Var Version (ZMod p)) : (ProvablePair QuietRange.Inputs field) (Witgen.FExpr (ZMod p)) :=
  Witgen.HintIndex.inputKeys (Input := ProvablePair QuietRange.Inputs field)
    "sp1.native.write_quiet_opening" [packed v.firstKey,packed v.lastKey]

/-- One physical row per distinct requested quiet version. The scheduler owns the count,
and the typed private index supplies only the fixed word row and the original ranks. -/
def generation : WitnessGeneration.Generation (ZMod p) RowInput := .demand {
  channel := versionChannel
  trigger := .pull
  guard v := .and (.feq (hint v).2 1) (Witgen.HintIndex.messageEq (hint v).1.version v)
  input v := pure (WitnessGeneration.privateWithMultiplicity (toElements (hint v).1), .witness 1)
}

/-- Native witness generation and guarded constraints of the counted quiet opening. -/
def component (memory : ByteMemory) : Component (ZMod p) :=
  { circuit := guarded memory, generation, Assumptions := (guarded memory).Assumptions }

end SP1Clean.WriteProbe.QuietOpening
