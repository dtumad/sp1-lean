module

public import SP1Clean.Proofs.Completeness.ByteProviderTables
import ToClean.Air.Tally

/-! # Funding the original Byte providers from native Clean reader interactions -/

public section

open Clean

namespace SP1Clean.Soundness.ByteProviderDemand
open Circuit Air.Flat Air.Flat.WitnessGeneration LookupAccessList Channels
variable {p : ℕ} [Fact p.Prime] [Fact (2^25 < p)]

/-- The normal native generator's demand tally on these evaluated reader interactions. -/
@[expose] def tally (reads : List (Interaction (ZMod p))) : Tally (ZMod p) := Tally.empty.addInteractions reads

/-- Reconstruct the field message of a projected lookup key. -/
@[expose] def fieldMessage (key : LookupKey) : Array (ZMod p) := (key.2.2.map Nat.cast).toArray

/-- Complete byte-channel key of an evaluated field message. -/
@[expose] def messageKey (msg : Array (ZMod p)) : LookupKey := (.Byte,"SP1Byte",msg.toList.map ZMod.val)

omit [Fact (2^25 < p)] in
private theorem field_messageKey (msg : Array (ZMod p)) : fieldMessage (messageKey msg) = msg := by
  simp [fieldMessage,messageKey,List.map_map,Function.comp_def]

/-- Active message support in the generator's own physical demand order. -/
@[expose] def requested (reads : List (Interaction (ZMod p))) : List LookupKey :=
  (tally reads).demands.map fun d => messageKey d.message

/-- Count reported by the original generator for a completely encoded byte-channel request. -/
@[expose] def readerCount (reads : List (Interaction (ZMod p))) (key : LookupKey) : ℕ :=
  ((tally reads).net ("SP1Byte",fieldMessage (p := p) key)).natAbs

/-- Typed local lookup guarantees are sufficient for the actual unit reads the original circuit
makes. The zero-weight physical sites can contain arbitrary messages. -/
theorem unit_guarantee_servable {i : Interaction (ZMod p)} (onByte : i.channel = byteChannel.toRaw)
    (pull : i.direction = .pull) (unit : i.mult = 1) (data : ProverData (ZMod p)) (honest : i.Guarantees data) :
    ByteServable (messageKey i.msg) := by
  rcases i with ⟨ch,dir,m,msg,arity⟩
  change ch = _ at onByte
  change dir = _ at pull
  change m = _ at unit
  subst ch dir m
  let r : ByteRow (ZMod p) := fromElements (⟨msg,arity⟩ : Vector _ (size ByteRow))
  have admitted : ByteRowSpec r := honest rfl rfl
  apply (byteRowSpec_iff_servable r).mp at admitted
  have eq : messageKey msg = byteLookupKey r := by
    change ((InteractionKind.Byte,"SP1Byte",msg.toList.map ZMod.val) : LookupKey) = _
    have cells : (toElements r).toArray = msg := congrArg Vector.toArray (ProvableType.toElements_fromElements _)
    rw [← cells]
    change (_,_,(toElements r).toList.map ZMod.val) = _
    rw [byteRow_toList]
    rfl
  exact eq ▸ admitted

/-- A generated reader's own requirements establish binary activity, so its own guarantees
admit the message whenever its physical multiplicity is nonzero. -/
theorem checked_reader {i : Interaction (ZMod p)} (onByte : i.channel = byteChannel.toRaw)
    (pull : i.direction = .pull) (data : ProverData (ZMod p)) (requirements : i.Requirements data)
    (honest : i.Guarantees data) (active : i.mult ≠ 0) : ByteServable (messageKey i.msg) := by
  apply unit_guarantee_servable onByte pull _ data honest
  rcases i with ⟨ch,dir,m,msg,arity⟩
  change ch = _ at onByte
  change dir = _ at pull
  subst ch dir
  exact (show m = 0 ∨ m = 1 from requirements).resolve_left active

omit [Fact (2^25 < p)] in
/-- All keys the native generator actually selects are valid if each original active reader
has its proper byte-channel guarantee. -/
theorem requested_servable (reads : List (Interaction (ZMod p)))
    (valid : ∀ i ∈ reads, i.mult ≠ 0 → ByteServable (messageKey i.msg)) :
    ∀ k ∈ requested reads, ByteServable k := by
  intro k used
  obtain ⟨d,active,rfl⟩ := List.mem_map.mp used
  obtain ⟨i,inside,same,nonzero⟩ := Tally.demand_origin (rows := reads) active
  have msg : i.msg = d.message := congrArg Prod.snd same
  rw [← msg]
  exact valid i inside nonzero

omit [Fact (2^25 < p)] in
/-- The original pull ledger is funded at its actual weights, including zero-weight rows.
Multiplicities accumulate in Clean's native integer tally before being cast into the field. -/
theorem readerCount_funds (reads : List (Interaction (ZMod p))) (msg : Array (ZMod p))
    (onByte : ∀ i ∈ reads, i.channel = byteChannel.toRaw)
    (pull : ∀ i ∈ reads, i.direction = .pull) :
    (readerCount reads (messageKey msg) : ZMod p) = -balanceOf reads msg := by
  have channel : ∀ i ∈ reads, i.channel.name = "SP1Byte" :=
    fun i hi => congrArg RawChannel.name (onByte i hi)
  rw [readerCount, field_messageKey, tally,
    ← Tally.intCast_net_addInteractions reads "SP1Byte" msg channel, Tally.net_of_pulls reads _ pull]
  simp

omit [Fact (2^25 < p)] in
/-- If a reader message is absent from the native support, its actual source count is zero. -/
theorem count_zero_of_absent (reads : List (Interaction (ZMod p))) (msg : Array (ZMod p))
    (absent : messageKey msg ∉ requested reads) : readerCount reads (messageKey msg) = 0 := by
  rw [readerCount,field_messageKey]
  by_contra count
  let d : Demand (ZMod p) := ⟨"SP1Byte",msg,(tally reads).net ("SP1Byte",msg)⟩
  have nonzero : d.multiplicity ≠ 0 := by intro zero; exact count (by rw [show (tally reads).net ("SP1Byte",msg) = 0 from zero]; rfl)
  have active : d ∈ (tally reads).demands := ((tally reads).mem_demands d).mpr ⟨rfl,nonzero⟩
  exact absent (List.mem_map.mpr ⟨d,active,rfl⟩)

end SP1Clean.Soundness.ByteProviderDemand
