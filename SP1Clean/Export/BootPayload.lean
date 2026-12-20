module

public import SP1Clean.Export.BootEditWitness
public import SP1Clean.Export.BootHostCheck
public import SP1Clean.Export.BootRamCharge
public import SP1Clean.Native.Operations.BoundaryPayloadEndpoints

/-! # Complete measurements for the payload retirement table

A checked byte opening is shared with the final RAM provider. The host
uses the advice masks. The public image fixes the initial RAM charge.
Together they force the two measurements carried by the terminal row.
-/

public section

open Clean

namespace SP1Clean.Export.BootPayload
open Circuit Semantics Machine FormalModel BootExecution BootRamSupport BoundaryPayload
/-- The same two measurements occur at the tips of the retirement path. -/
abbrev Measurements := ProvablePair (fields 3) (fields 3)

/-- The two sums use disjoint host fields and the same public budget. -/
def Joint (add : AddressSum.Inputs SP1Field → Prop) (limit base : Nat)
    (ram : fields 3 SP1Field → Prop) (host : fields 3 SP1Field → fields 3 SP1Field → Prop) (z : Measurements SP1Field) : Prop :=
  ∃ mem lo hi, ram mem ∧ host lo hi ∧
    BootTotals.Charge add limit (Address.ofNat base) lo z.1 ∧
    BootTotals.Charge add limit mem hi z.2

/-- Natural meaning of both endpoints, including their range guards. -/
@[expose] def Measured (limit a b : Nat) (z : Measurements SP1Field) : Prop :=
  EndpointsFit limit a b ∧ z = (Address.ofNat a, Address.ofNat b)

private theorem joint_iff {limit first last h k : Nat} (small : limit ≤ 2^29+124)
    {ram : fields 3 SP1Field → Prop} {host : fields 3 SP1Field → fields 3 SP1Field → Prop}
    (r : ∀ a, ram a ↔ first ≤ limit ∧ last ≤ limit ∧ a = Address.ofNat last)
    (io : ∀ a b, host a b ↔ h ≤ limit ∧ k ≤ limit ∧ a = Address.ofNat h ∧ b = Address.ofNat k)
    (z : Measurements SP1Field) :
    Joint AddressSum.Spec limit first ram host z ↔
      Measured limit (first + h + 8) (last + k + 8) z := by
  constructor
  · rintro ⟨mem, lo, hi, m, o, start, stop⟩
    obtain ⟨a, b, rfl⟩ := (r _).mp m
    obtain ⟨p, q, rfl, rfl⟩ := (io _ _).mp o
    obtain ⟨s, left⟩ := (BootTotals.charge_iff small a p _).mp start
    obtain ⟨t, right⟩ := (BootTotals.charge_iff small b q _).mp stop
    exact ⟨⟨by omega, by omega, s, t⟩, Prod.ext left right⟩
  · rintro ⟨⟨_, _, s, t⟩, rfl⟩
    have a : first ≤ limit := by omega
    have b : last ≤ limit := by omega
    have p : h ≤ limit := by omega
    have q : k ≤ limit := by omega
    exact ⟨_, _, _, (r _).mpr ⟨a, b, rfl⟩, (io _ _).mpr ⟨p, q, rfl, rfl⟩,
      (BootTotals.charge_iff small a p _).mpr ⟨s, rfl⟩,
      (BootTotals.charge_iff small b q _).mpr ⟨t, rfl⟩⟩

variable {c : BootClaim} {l : Layout}

/-- All terminal arithmetic reads fixed-size ranges. In particular the patch is
never decoded to construct the verifier. -/
def Checked (test : BootRamLanes.Lane SP1Field → Prop) (coordinate : fields 3 SP1Field → Prop)
    (add : AddressSum.Inputs SP1Field → Prop) (c : BootClaim)
    (a : Advice l.advice c.publicInputs.replies.length SP1Field)
    (edits : BootRamBytes.Input l.words SP1Field) (z : Measurements SP1Field) : Prop :=
  Joint add c.limits.boundaryBytes (support c.image.memorySnapshot)
    (BootRamCharge.Checked test coordinate add c.image.memorySnapshot c.limits.boundaryBytes edits)
    (BootHostCheck.Valid add c a) z

private theorem total (s : ExecutionSnapshot) (t : MemorySnapshot)
    (empty : s.sail.output = #[]) (same : s.sail.memorySnapshot = t) :
    s.resources .boundaryBytes = support t + s.host.payloadCost + 8 := by
  rw [BootHostBudget.boundary_eq s empty, ← same]
  rfl

/-- Specialize the endpoint substitution to any well-formed edit assignment,
including assignments that fail some other table or ledger. -/
theorem checked_iff (w : EditWitness c l) (controls : w.Controls)
    (small : c.limits.boundaryBytes ≤ 2^29+124)
    (queues : l.advice.queue ≤ c.limits.boundaryBytes)
    (outputs : l.advice.output ≤ c.limits.boundaryBytes)
    {x : BootChangeCheck.Input l.words SP1Field} {counts : BootChangeCheck.Counts c.image.memorySnapshot SP1Field}
    {b : ProvableVector BootRamBytes.Witness l.words SP1Field}
    (same : x.1.1 = w.edits) (ok : BootChangeCheck.Valid c.image.memorySnapshot x counts)
    (bytes : (BootRamBytes.circuit l.words).Spec (x.1, b)) (z : Measurements SP1Field) :
    Checked (l := l) BootRamLanes.lane.Spec BootWordCheck.coordinate AddressSum.Spec
      c w.advice (x.1, b) z ↔ Measured c.limits.boundaryBytes
        ((c.boot w.hints).resources .boundaryBytes) (w.packed.target.resources .boundaryBytes) z := by
  have good : BootChangeCheck.Accepts c.image.memorySnapshot x.1.1 := ⟨x.1.2, x.2, counts, ok⟩
  rw [same] at good
  have memory := w.memory ⟨good, controls⟩
  rw [← same] at memory
  rw [total _ _ rfl (source_memory c w.hints), total _ _ rfl memory]
  apply joint_iff small (BootRamCharge.checked_iff small ok bytes)
  exact fun a d => BootHostCheck.valid_iff c w.advice a d controls.2 small queues outputs
    haltPc (endpointClock w.cells.toArray) (BootChangeCheck.entries w.edits)

end SP1Clean.Export.BootPayload
