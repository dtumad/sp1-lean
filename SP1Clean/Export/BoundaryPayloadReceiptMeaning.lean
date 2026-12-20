module

public import SP1Clean.Export.BoundaryPayloadRamMeasure
public import SP1Clean.Proofs.Completeness.BoundaryPayloadMeaning
public import SP1Clean.Soundness.BoundaryPayloadCutSources
public import SP1Clean.Export.BoundaryPayloadSourceRecords

/-! # Relating checked signed receipts to original RAM and host messages

The same captured source message determines both the retirement cutoff and the
signed byte contribution. RAM counts all eight lanes of each authenticated word.
The host calculation inspects the actual classified emission and unpadded length.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Semantics BoundaryPayload WriteEffects

private theorem count_word (w : BitVec 64) :
    Address.toNat (#v[(WordCount.count w : SP1Field),0,0] : fields 3 SP1Field) = TraceGen.MemoryHistoryAccess.liveOctets w := by
  have fits : WordCount.count w < SP1Prime := (WordCount.count_le w).trans_lt (by decide)
  simp only [Address.toNat,circuit_norm,ZMod.val_zero,zero_mul,add_zero,WordCount.semantic]
  exact ZMod.val_natCast_of_lt (WordCount.semantic w ▸ fits)

/-- The RAM receiver computes the actual old and posted octet difference at the original clock. -/
theorem ram_before (cut : ℕ) (r : Ram SP1Field) (bounded : r.clock.Bounded) :
    (r.receipt (WordCount.count r.prior.toBitVec64) (WordCount.count r.next.toBitVec64)).beforeCut cut =
      ramBefore cut r.transfer := by
  simp only [Contribution.beforeCut,Ram.receipt,ramBefore,Ram.transfer,r.clock.time bounded,count_word]
  rfl

/-- On an active original HINT_READ, the receipt charges precisely the removed queue item. -/
theorem hint_before (cut : ℕ) (r : Host SP1Field) (good : r.Valid) (read : r.hint = 1) :
    r.receipt.beforeCut cut = hostBefore cut r.header := by
  have paid := Host.hint_change good read
  have c := congrArg PayloadChange.consumed paid
  have p := congrArg PayloadChange.produced paid
  change Address.toNat r.consumed = _ at c
  change Address.toNat r.produced = _ at p
  simp only [Contribution.beforeCut,Host.receipt,hostBefore,hostClock,hostDelta,Host.header_hint r read,circuit_norm,
    r.clock.time good.2.2.1,c,p]
  split_ifs <;> omega

/-- The same released host route determines both the native receipt and the semantic host cost. -/
theorem write_before (cut : ℕ) (r : Host SP1Field) (good : r.Valid) (write : r.hint = 0) (fd : BitVec 64)
    (classified : r.route = ((WriteRoute.ofDescriptor fd).tag : SP1Field)) :
    r.receipt.beforeCut cut = hostBefore cut r.header := by
  have paid := Host.write_change good write fd classified
  have c := congrArg PayloadChange.consumed paid
  have p := congrArg PayloadChange.produced paid
  change Address.toNat r.consumed = _ at c
  change Address.toNat r.produced = _ at p
  simp only [Contribution.beforeCut,Host.receipt,hostBefore,hostClock,hostDelta,Host.header_write r write,zero_ne_one,ite_false,
    c,p,classified,semantic_flags]
  cases route : WriteRoute.ofDescriptor fd
  all_goals simp [WriteRoute.payloadChange,routeFlags,DispatchFlags.hook]

private theorem flag_cases (tag : SP1Field) : ∃ route, flagsFor tag = routeFlags route := by
  by_cases z : tag = 0
  · exact ⟨.ignored,z ▸ semantic_flags 0⟩
  by_cases o : tag = 1
  · exact ⟨.stdout,o ▸ semantic_flags 1⟩
  by_cases e : tag = 2
  · exact ⟨.stderr,e ▸ semantic_flags 2⟩
  by_cases p : tag = 13
  · exact ⟨.publicValues,p ▸ semantic_flags 13⟩
  by_cases d : tag = 14
  · exact ⟨.hint,d ▸ semantic_flags 14⟩
  exact ⟨.hook 0,by simp only [flagsFor,flagValue,z,o,e,p,d,ite_false,routeFlags]⟩

/-- The signed physical receiver measures the header it consumed on every locally permitted row. -/
theorem host_before (cut : ℕ) (r : Host SP1Field) (valid : r.Valid) : r.receipt.beforeCut cut = hostBefore cut r.header := by
  rcases valid.2.1 with write | read
  · obtain ⟨route,flags⟩ := flag_cases r.route
    have paid := r.write_change_of_flags valid write route flags
    have c := congrArg PayloadChange.consumed paid
    have p := congrArg PayloadChange.produced paid
    change Address.toNat r.consumed = _ at c
    change Address.toNat r.produced = _ at p
    simp only [Contribution.beforeCut,Host.receipt,hostBefore,hostClock,hostDelta,Host.header_write r write,zero_ne_one,ite_false,c,p,flags]
    cases route <;> simp [WriteRoute.payloadChange,routeFlags,DispatchFlags.hook]
  · exact hint_before cut r valid read

end SP1Clean.Export.NativeShard.SpatialReads.Payload
