module

public import SP1Clean.Export.HintOccupancyInstallation
import SP1Clean.Export.SpatialOriginalSlots
public import SP1Clean.Soundness.BoundaryPayloadRamSources
public import SP1Clean.Soundness.BoundaryPayloadHostSources

/-! # The thirteen original payload-change publishers

The nine ordinary RAM ports, both HINT_READ word variants, and the actual
HINT_READ and WRITE headers are located in the previously assembled verifier.
Each replacement preserves the same physical data and the entire old ledger.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Soundness Semantics BoundaryPayload

/-- The native verifier already authenticating both live queue peaks. -/
abbrev prior := HintPeaks.assembly

/-- Either a genuine RAM port or one retiring host header. -/
abbrev Publisher := Sum RamSources.Family HostSources.Family

private def ramSource : RamSources.Family → WriteProbe.AccessInventory.Source
  | .ordinary id _ => .ordinary id
  | .hint last => .host (.word last)

/-- Original supervisor slot to be relabeled. -/
def position : Publisher → ℕ
  | .inl ram => WriteSourceRegistry.position (ramSource ram)
  | .inr .hintRead => 63
  | .inr .write => 106

/-- Source families come from the ordinary RAM inventory and the four fixed host positions. -/
@[expose] def publishers : List Publisher :=
  (RamSources.instructions.attach.map (fun i => .inl (.ordinary i.val i.property))) ++
    [.inl (.hint false),.inl (.hint true),.inr .hintRead,.inr .write]

theorem distinct_positions : (publishers.map position).Nodup := by decide

variable (ctx : InstalledAssembly.Context)

/-- The read-back or cumulative component whose original physical arrays are retained. -/
@[expose] def original : Publisher → Component SP1Field
  | .inl f => RamSources.original f
  | .inr f => HostSources.original (HostResources.names ctx) f

/-- The original component with its one additional mandatory publication. -/
@[expose] def publisher : Publisher → Component SP1Field
  | .inl f => RamSources.component f
  | .inr f => HostSources.component (HostResources.names ctx) f

/-- The two allocation decorations preserve each earlier host-resource component. -/
theorem retains {i : ℕ} (small : i < 109) :
    (prior ctx).tables[i]? = (HostResources.assembly ctx).tables[i]? :=
  HintPeaks.retains_host ctx (by omega) (by omega) (by omega)

private theorem ram_index (f : RamSources.Family) :
    7 ≤ WriteSourceRegistry.position (ramSource f) ∧ WriteSourceRegistry.position (ramSource f) < 98 ∧
      WriteSourceRegistry.position (ramSource f) ≠ 63 := by
  cases f with
  | ordinary id _ => cases id <;> exact of_decide_eq_true rfl
  | hint last => cases last <;> decide

/-- Every selected slot contains the actual old publisher before the new receipt is added. -/
theorem original_at (f : Publisher) : (prior ctx).tables[position f]? = some (original ctx f) := by
  cases f with
  | inl ram =>
    let i := WriteSourceRegistry.position (ramSource ram)
    obtain ⟨lower,upper,other⟩ := ram_index ram
    change (prior ctx).tables[i]? = some (RamSources.original ram)
    change 7 ≤ i at lower
    change i < 98 at upper
    change i ≠ 63 at other
    rw [retains ctx (by omega), HostResources.retains_spatial ctx (by omega) (by omega) other (by omega)]
    refine (spatial_component_at ctx ⟨i,upper⟩ (show 3 ≤ i by omega)).trans ?_
    rw [WriteSourceRegistry.publisher_at]
    cases ram <;> rfl
  | inr f =>
    cases f with
    | hintRead =>
      change (prior ctx).tables[63]? = _
      rw [retains ctx (by decide)]
      exact ((HostResources.appended ctx).prefixSlot (HostResources.hintMeter ctx)).lookup
    | write =>
      change (prior ctx).tables[106]? = _
      rw [retains ctx (by decide)]
      exact ((HostResources.appended ctx).prefixSlot (HostResources.readMeter ctx)).lookup

/-- The source name and circuit remain the originals on every previously registered channel. -/
theorem sameRows (f : Publisher) :
    Component.SameRows (fun ch => ch ≠ ramChannel.toRaw ∧ ch ≠ headerChannel.toRaw) (publisher ctx f) (original ctx f) := by
  cases f with
  | inl ram =>
    have same := RamSources.sameRows ram
    exact ⟨same.name,same.width,same.fixed,same.constraints,same.lookups,fun ch keep => same.interactions ch keep.1⟩
  | inr host =>
    have same := HostSources.sameRows (HostResources.names ctx) host
    exact ⟨same.name,same.width,same.fixed,same.constraints,same.lookups,fun ch keep => same.interactions ch keep.2⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
