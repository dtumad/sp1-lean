module

public import SP1Clean.Proofs.Completeness.WriteQuietOpeningTable
public import SP1Clean.Circuits.Channels.Channels

/-! # Physical interactions of an untouched WRITE opening

Each physical row reads its fixed word and ordered gap, then publishes the clipped version at
the requested multiplicity. Local clipping arithmetic is independent of the shared Byte ledger.
-/

public section

open Clean hiding Table

namespace SP1Clean.WriteProbe.QuietOpening

open Circuit Air.Flat Semantics Channels
open scoped Classical

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- The complete guarded component emits exactly three signed sites in physical order. -/
theorem physical_sites (memory : ByteMemory) :
    (component (p := p) memory).operations.interactions.map (fun i => (i.channel,i.direction)) =
      [((source memory).channel.toRaw,.pull),(OrderedMemoryGap.channel.toRaw,.pull),(versionChannel.toRaw,.push)] := by
  rw [Component.interactions_eq]
  change (((Guarded.main (circuit memory) (guardSupported memory) (varFromOffset RowInput 0)).operations (size RowInput)).interactions.map _) = _
  rw [Guarded.main_interactions,List.map_map]
  change (((main memory _).operations _).interactions.map (fun i => (i.channel,i.direction))) = _
  rw [main_interactions]
  rfl

/-- An installed opening table has an empty Byte ledger at every height and prover-data store. -/
theorem no_byte (memory : ByteMemory) (t : Table (ZMod p)) (registered : t.component = component memory) :
    t.interactionsWith byteChannel.toRaw = [] := by
  apply t.interactionsWith_nil_of_channel_not_mem
  rw [registered]
  change byteChannel.toRaw ∉ [(source (p := p) memory).channel.toRaw,OrderedMemoryGap.channel.toRaw,versionChannel.toRaw]
  have ne {a b : RawChannel (ZMod p)} (h : a.arity ≠ b.arity) : a ≠ b := fun eq => h (congrArg RawChannel.arity eq)
  exact fun member => (List.mem_cons.mp member).elim (ne (of_decide_eq_true rfl)) (fun rest =>
    (List.mem_cons.mp rest).elim (ne (of_decide_eq_true rfl)) (fun last => ne (of_decide_eq_true rfl) (List.mem_singleton.mp last)))

end SP1Clean.WriteProbe.QuietOpening
