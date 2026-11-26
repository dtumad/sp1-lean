import SP1Clean.Export.SpatialOriginalBytePartition
import SP1Clean.Export.SpatialObserverByteCapacity

/-! # Occurrence capacity of the installed spatial Byte channel

The public verifier and the last 25 tables contribute their literal ledger lengths. The two
original client ranges cover the rest of the demand used to regenerate the provider bank.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat
private abbrev byte := (Channels.byteChannel (p := SP1Prime)).toRaw

/-- Count every request outside the provider bank, including disabled sites, by physical range. -/
theorem reader_sites_le (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx)) :
    (ByteFunding.readers ctx w).length ≤
      instructionAndReadByteSites ctx w + originalResidualByteSites ctx w + observerAndVerifierByteSites w := by
  have tail := List.take_append_drop 43 (w.tables.drop 55)
  rw [List.drop_drop] at tail
  have clients := original_reader_sites_le ctx w
  simp only [List.flatMap_append,List.length_append] at clients
  have cover := congrArg (fun ts : List (Table (ZMod SP1Prime)) => (ts.flatMap (·.interactionsWith byte)).length) tail
  simp only [List.flatMap_append,List.length_append] at cover
  change _ + ((w.tables.drop 98).flatMap (·.interactionsWith byte)).length =
    ((w.tables.drop 55).flatMap (·.interactionsWith byte)).length at cover
  simp only [ByteFunding.readers,observerAndVerifierByteSites,List.flatMap_append,List.length_append]
  let count := fun ts : List (Table (ZMod SP1Prime)) => (ts.flatMap (·.interactionsWith byte)).length
  let publicSites := (w.verifierInteractionsWith byte).length
  change count (w.tables.take 32) + count ((w.tables.drop 55).take 43) ≤
    instructionAndReadByteSites ctx w + originalResidualByteSites ctx w at clients
  change count ((w.tables.drop 55).take 43) + count (w.tables.drop 98) = count (w.tables.drop 55) at cover
  change publicSites + (count (w.tables.take 32) + count (w.tables.drop 55)) ≤
    instructionAndReadByteSites ctx w + originalResidualByteSites ctx w + (publicSites + count (w.tables.drop 98))
  omega

/-- The complete funded channel fits at the physical costs of the instruction, boundary,
observer and verifier rows, including every occurrence in the regenerated provider bank. -/
theorem funded_byte_length_le {ctx : InstalledAssembly.Context} (w : EnsembleWitness (withCumulativeResources ctx))
    (typed : WriteByteConsumers.Reads (ByteFunding.readers ctx w))
    (instructions : instructionAndReadByteSites ctx w ≤ 1024983040)
    (boundaries : originalResidualByteSites ctx w ≤ 71938999)
    (observers : observerAndVerifierByteSites w ≤ 403570700) :
    ((ByteFunding.replace ctx w typed).interactionsWith byte).length ≤ 1500951746 := by
  exact (ByteFunding.length_le ctx w typed).trans <| Nat.add_le_add_right ((reader_sites_le ctx w).trans
    (Nat.add_le_add (Nat.add_le_add instructions boundaries) observers)) 459007

end SP1Clean.Export.NativeShard.SpatialReads
