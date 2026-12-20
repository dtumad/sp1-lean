module

public import SP1Clean.Native.Operations.WriteQuietOpening
public import ToClean.Air.HintIndex
public import ToClean.Air.FixedPrefix
import ToClean.Circuit.EmptyChannelInterface
public import ToClean.Circuit.Guarded

/-! # Physical quiet word openings

Clean's demand scheduler counts repeated pulls of the same complete version on one
row. The two unit reads pay for its fixed word and its original ordered Memory edge.
Padding keeps the physical occurrences at zero weight.
-/

public section

open Clean

namespace SP1Clean.WriteProbe.QuietOpening

open Circuit Air.Flat Semantics

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- The local clipping circuit preserves the physical order of the two reads and the counted version. -/
theorem main_interactions (memory : ByteMemory) (r : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main memory r).operations offset).interactions =
      [((source memory).channel.pulled ⟨r.1.source,1⟩).toRaw,
        (OrderedMemoryGap.channel.pulled (r.1.previous,r.1.current)).toRaw,(versionChannel.emitted r.2 r.1.version).toRaw] := by
  have localOnly := (QuietRange.circuit (p := p)).base.interactions_eq_nil_of_channels_eq_nil rfl r.1 offset
  simp only [main,circuit_norm,FormalAssertion.toSubcircuit_interactions]
  change _ :: _ :: (((QuietRange.circuit.main r.1).operations offset).interactions ++ _) = _
  rw [localOnly]
  rfl

instance guardSupported (memory : ByteMemory) : Guarded.Supported (circuit (p := p) memory) where
  noLookups := by
    intro input offset
    rw [GeneralFormalCircuit.toSubcircuit_toFlat,Operations.lookups_toFlat]
    simp [circuit,main,QuietRange.circuit,QuietRange.main,WordOrder.circuit,WordOrder.lookups,
      MemoryRank.circuit,MemoryRank.lookups,AddressOrder.circuit,AddressOrder.main,
      WordRangeCheck.circuit,WordRangeCheck.main,Gadgets.IsZeroField.circuit,
      Gadgets.ToBits.rangeCheck,Gadgets.ToBits.toBits,Gadgets.ToBits.main,Gadgets.Equality.main,circuit_norm]
  channelsNeutral := by
    intro ch present
    change ch ∈ [(source memory).channel.toRaw,OrderedMemoryGap.channel.toRaw,versionChannel.toRaw] at present
    simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl | rfl | rfl <;> infer_instance
  declared := by
    intro input offset interaction present direction
    rw [GeneralFormalCircuit.toSubcircuit_interactions] at present
    change interaction ∈ ((main memory input).operations offset).interactions at present
    rw [main_interactions] at present
    simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl | rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · contradiction

/-- The physical activity bit guards the counted version as well as both of its source reads. -/
abbrev RowInput := ProvablePair Inputs field

/-- Gate both reads and the counted version publication with the physical row activity bit. -/
@[expose] def guarded (memory : ByteMemory) : GeneralFormalCircuit (ZMod p) RowInput unit :=
  Guarded.circuit (circuit memory) (guardSupported memory)

/-- Pack the three key limbs for the private hint index. -/
def packed (a : Var (fields 3) (ZMod p)) : Clean.U64Expr (ZMod p) :=
  a[0].val + a[1].val * 65536 + a[2].val * 4294967296

/-- Look up the candidate quiet interval at its two endpoints. -/
def hint (v : Var Version (ZMod p)) : (ProvablePair QuietRange.Inputs field) (Clean.FExpr (ZMod p)) :=
  Witgen.HintIndex.inputKeys (Input := ProvablePair QuietRange.Inputs field)
    "sp1.native.write_quiet_opening" [packed v.firstKey,packed v.lastKey]

/-- One physical row per distinct requested quiet version. The scheduler owns the count,
and the typed private index supplies only the fixed word row and the original ranks. -/
@[expose] def generation : WitnessGeneration.Generation (ZMod p) RowInput := .demand {
  channel := versionChannel
  trigger := .pull
  guard v := .and (.feq (hint v).2 1) (Witgen.HintIndex.messageEq (hint v).1.version v)
  input v := pure (WitnessGeneration.privateWithMultiplicity (toElements (hint v).1), .witness 1)
}

/-- Native witness generation and guarded constraints of the counted quiet opening. -/
@[expose] def component (memory : ByteMemory) : Component (ZMod p) :=
  { circuit := guarded memory, generation, Assumptions := (guarded memory).Assumptions }

end SP1Clean.WriteProbe.QuietOpening
