module

public import SP1Clean.Export.SpatialOriginalBytePartition
public import SP1Clean.Export.SpatialObserverByteCapacity

/-! # Occurrence capacity of the installed spatial Byte channel

The public verifier and the last 25 tables contribute their literal ledger lengths. The two
original client ranges cover the rest of the demand used to regenerate the provider bank.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat

/-- Count every request outside the provider bank, including disabled sites, by physical range. -/
theorem reader_sites_le (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx)) :
    (ByteFunding.readers ctx w).length ≤
      instructionAndReadByteSites ctx w + originalResidualByteSites ctx w + observerAndVerifierByteSites w := by
  rw [ByteFunding.readers_parts, List.length_append, List.length_append, observerAndVerifierByteSites,
    Nat.add_left_comm]
  exact Nat.add_le_add_right (original_reader_sites_le ctx w) _

/-- The complete funded channel fits at the physical costs of the instruction, boundary,
observer and verifier rows, including every occurrence in the regenerated provider bank. -/
theorem funded_byte_length_le {ctx : InstalledAssembly.Context} (w : EnsembleWitness (withCumulativeResources ctx))
    (typed : WriteByteConsumers.Reads (ByteFunding.readers ctx w))
    (instructions : instructionAndReadByteSites ctx w ≤ 1024983040)
    (boundaries : originalResidualByteSites ctx w ≤ 71938999)
    (observers : observerAndVerifierByteSites w ≤ 403570700) :
    ((ByteFunding.replace ctx w typed).interactionsWith Channels.byteChannel.toRaw).length ≤ 1500951746 := by
  exact (ByteFunding.length_le ctx w typed).trans <| Nat.add_le_add_right ((reader_sites_le ctx w).trans
    (Nat.add_le_add (Nat.add_le_add instructions boundaries) observers)) 459007

end SP1Clean.Export.NativeShard.SpatialReads
