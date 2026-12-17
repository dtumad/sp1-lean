module

import SP1Clean.Math.WordEquality
public import SP1Clean.Proofs.Completeness.WriteQuietLedgers
public import SP1Clean.Proofs.Completeness.WriteProbeTable
public import SP1Clean.Semantics.Memory.MemorySpan
import ToClean.Air.GuardedLedger

/-! # Serving the actual word reads of a quiet WRITE opening

A packet supplies the incoming clock and an untouched span inside its aligned word
footprint. The opening table publishes one version at the span's exact natural width.
The ordinary probe table consumes that version once for each cell at the packet clock.
-/

public section

namespace SP1Clean.WriteProbe.QuietOpening

open Circuit Air.Flat Semantics

/-- A shared source interval clipped to a single real packet's word window. -/
structure PacketOpening (F : Type) where
  /-- Aligned word window inside both the packet footprint and one constant source run. -/
  span : MemorySpan
  /-- Incoming clock of the actual WRITE packet. -/
  clock : fields 3 F
  /-- Fixed word, inclusive keys and adjacent original Memory ranks supplied on the wire. -/
  range : QuietRange.Inputs F

namespace PacketOpening

variable {p : ℕ} [Fact p.Prime]

/-- The physical row carries the multiplicity of this particular packet's reads. -/
@[expose] def supply (o : PacketOpening (ZMod p)) : Inputs (ZMod p) :=
  (o.range, (o.span.pastLastCell - o.span.address / 8 : ℕ))

/-- Each active probe uses the original packet clock and the shared full-width version. -/
@[expose] def probes (o : PacketOpening (ZMod p)) : List (WriteProbe.Inputs (ZMod p)) :=
  o.span.cells.map fun cell => populate o.range.version (Address.ofNat (8 * cell)) o.clock

/-- Every read of a clipped span meets the ordinary probe circuit's prover assumptions. -/
theorem probes_honest [Fact (2^17 < p)] (o : PacketOpening (ZMod p)) (valid : QuietRange.Spec o.range)
    (sourceWord : Word.isU64 o.range.source.value) (time : Address.Bounded o.clock)
    (first : Address.toNat o.range.firstKey = 8 * (o.span.address / 8))
    (last : Address.toNat o.range.lastKey = (o.span.pastLastCell - 1) * 8) :
    ∀ q ∈ o.probes, WriteProbe.ProverAssumptions q := by
  intro q used
  obtain ⟨cell,inside,rfl⟩ := List.mem_map.mp used
  obtain ⟨lo,hi⟩ := (o.span.mem_cells_iff_range _).mp inside
  have upper := Address.toNat_lt valid.lastBound
  have guest := valid.guest
  have keyBound : 8*cell < 2^48 := by omega
  have maxClock : (Address.ofNat (p := p) (2^48-1)) = #v[65535,65535,65535] := rfl
  have zeroClock := Address.ofNat_zero (p := p)
  have clockLimit := Address.toNat_lt time
  refine ⟨?_,rfl⟩
  change Address.Bounded (Address.ofNat (p := p) (8*cell)) ∧ ValidKey (Address.toNat (Address.ofNat (p := p) (8*cell))) ∧
    Word.isU64 o.range.source.value ∧ Address.Bounded (0 : fields 3 (ZMod p)) ∧ Address.Bounded o.clock ∧
    Address.Bounded (#v[65535,65535,65535] : fields 3 (ZMod p)) ∧ Address.toNat (0 : fields 3 (ZMod p)) ≤ Address.toNat o.clock ∧
    Address.toNat o.clock ≤ Address.toNat (#v[65535,65535,65535] : fields 3 (ZMod p)) ∧ Address.Bounded o.range.firstKey ∧
    Address.Bounded o.range.lastKey ∧ Address.toNat o.range.firstKey ≤ Address.toNat (Address.ofNat (p := p) (8*cell)) ∧
    Address.toNat (Address.ofNat (p := p) (8*cell)) ≤ Address.toNat o.range.lastKey
  rw [← zeroClock,← maxClock,Address.toNat_ofNat _ keyBound,Address.toNat_ofNat 0 (by decide),
    Address.toNat_ofNat _ (by decide : 2^48-1 < 2^48)]
  exact ⟨Address.bounded_ofNat _,Or.inr ⟨by omega,keyBound,by omega⟩,sourceWord,Address.bounded_ofNat _,time,
    Address.bounded_ofNat _,Nat.zero_le _,by omega,valid.firstBound,valid.lastBound,by omega,by omega⟩

/-- The physical read receipts carry the exact fixed memory words, in increasing address
order and at the original packet clock. All four word limbs participate in this equality. -/
theorem probe_receipts [Fact (2^17 < p)] (o : PacketOpening (ZMod p)) (memory : ByteMemory)
    (member : (source memory).Spec o.range.source) (valid : QuietRange.Spec o.range) (time : Address.Bounded o.clock)
    (first : Address.toNat o.range.firstKey = 8 * (o.span.address / 8))
    (last : Address.toNat o.range.lastKey = (o.span.pastLastCell - 1) * 8) :
    o.probes.map WriteProbe.Inputs.read = o.span.cells.map (fun i =>
      WriteProbe.Read.mk (Address.ofNat (8 * i)) o.clock (Semantics.bitVecToWord (memory.readWord (8 * i)))) := by
  rw [probes,List.map_map]
  apply List.map_congr_left
  intro i inside
  let q := populate o.range.version (Address.ofNat (8 * i)) o.clock
  have word := (memory.wordTable_bounds _ _ member).2.2
  have occurs : q ∈ o.probes := List.mem_map.mpr ⟨i,inside,rfl⟩
  have probe := (o.probes_honest valid word time first last q occurs).1
  have sampled := (valid.read memory _ member probe rfl).2.2.2.2
  have edge := Address.toNat_lt valid.lastBound
  have stop := ((o.span.mem_cells_iff_range i).mp inside).2
  change Word.toBitVec64 o.range.source.value = memory.readWord (Address.toNat (Address.ofNat (p := p) (8 * i))) at sampled
  rw [Address.toNat_ofNat _ (by omega)] at sampled
  have same := Word.eq_of_toBitVec64_eq word (Semantics.isU64_bitVecToWord _)
    (sampled.trans (Semantics.toBitVec64_bitVecToWord _).symm)
  exact congrArg (WriteProbe.Read.mk (Address.ofNat (8 * i)) o.clock) same

private theorem pull_cells (o : PacketOpening (ZMod p)) (msg : Array (ZMod p)) :
    balanceOf ((o.probes.map (·.version)).map versionChannel.pulledValue) msg =
      -(if (versionChannel.pulledValue o.range.version).msg = msg then o.supply.2 else 0) := by
  have point (cells : List ℕ) :
      balanceOf (cells.map (fun _ => versionChannel.pulledValue o.range.version)) msg =
        -(if (versionChannel.pulledValue o.range.version).msg = msg then (cells.length : ZMod p) else 0) := by
    induction cells with
    | nil => simp [balanceOf]
    | cons x xs ih =>
      rw [List.map_cons,balanceOf_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
      split <;> simp [Channel.pulledValue,Interaction.signedMult]
  simpa only [probes,List.map_map,Function.comp_def,populate,MemorySpan.length_cells,supply] using point o.span.cells

/-- The opening and probe tables have zero signed version balance at every payload.
The length counts their actual padded rows, including duplicate packets and idle rows. -/
theorem versions_funded [Fact (2^17 < p)] (memory : ByteMemory) (openings : List (PacketOpening (ZMod p))) (data : ProverData (ZMod p))
    (supplyHeight probeHeight) :
    let supplies := openings.map supply
    let requests := openings.flatMap probes
    let emitted := (QuietOpening.table memory supplies data supplyHeight).interactionsWith versionChannel.toRaw
    let pulled := (WriteProbe.table requests data probeHeight).interactionsWith versionChannel.toRaw
    (emitted ++ pulled).length = WitnessGeneration.demandHeight supplies.length + WitnessGeneration.demandHeight requests.length ∧
      LogUpBalanced (emitted ++ pulled) := by
  intro supplies requests emitted pulled
  dsimp only [emitted,pulled]
  rw [QuietOpening.table_versions,WriteProbe.table_versions,← List.map_eq_flatMap]
  refine ⟨by simp only [List.length_append,List.length_map,WitnessGeneration.guardedRows_length,physicalInputs_length],?_⟩
  intro msg
  rw [balanceOf_append,WitnessGeneration.guarded_emit_sum versionChannel supplies Prod.snd (fun r => r.1.version),
    physicalInputs,WitnessGeneration.guarded_pull_sum versionChannel requests (·.version)]
  change balanceOf ((openings.map supply).map _) msg + balanceOf (((openings.flatMap probes).map _).map _) msg = 0
  clear pulled emitted requests supplies probeHeight supplyHeight
  induction openings with
  | nil => simp [balanceOf]
  | cons o os ih =>
    simp only [List.map_cons,List.flatMap_cons,List.map_append,balanceOf_cons,balanceOf_append,pull_cells]
    by_cases hit : (toElements o.range.version).toArray = msg <;>
      simp only [supply,Channel.emittedValue,Channel.pulledValue,Interaction.signedMult,hit,ite_true,
        ite_false,neg_zero,zero_add] at ih ⊢ <;> linear_combination ih

end PacketOpening
end SP1Clean.WriteProbe.QuietOpening
