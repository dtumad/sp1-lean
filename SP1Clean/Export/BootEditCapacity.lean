module

public import SP1Clean.Export.BootChangeCheck
import SP1Clean.Export.BootSlotCapacity
import SP1Clean.Export.FixedRamCapacity
import SP1Clean.Semantics.Memory.ChangeCapacity

/-! # Capacity of the field opening over the original boot execution -/

public section

open Clean

namespace SP1Clean.Export.BootChangeCheck
open Circuit Air.Flat Semantics Machine FormalModel FinalMemoryChange BootExecution

/-- A successful compiler run determines the original endpoint and the
complete release execution without any additional provider assumptions. -/
theorem compiled_path {c : BootClaim} {hs : List Bytes} {t : ExecutionSnapshot} {w : OpenedWitness c}
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (made : compileTrace? c hs = some (t, w)) :
    Shard.ReleaseStatementExecution c.limits SP1Prime c.commitments c.image (c.boot hs) t w.events := by
  have compiled : compileOpened? c hs = some w := by rw [compileOpened?, made]; rfl
  have run := (compileOpened?_isSome_iff c preset hs).mp (Option.isSome_iff_exists.mpr ⟨_, compiled⟩)
  obtain ⟨es, target, found, path, _⟩ := (executes_iff_run c hs).mp run
  rw [(compileTrace?_source made).2.1] at found
  cases found
  exact path

/-- The original execution supplies enough room for the minimal patch of
the complete memory, including GPRs. This bound is independent of table padding. -/
theorem compiled_fits {c : BootClaim} {hs : List Bytes} {t : ExecutionSnapshot} {w : OpenedWitness c}
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (made : compileTrace? c hs = some (t, w)) :
    (BootProviders.releaseCapacity c).words < SP1Prime ∧
      (c.image.memorySnapshot.openPatch? t.sail.memorySnapshot (BootProviders.releaseCapacity c).words).isSome = true := by
  have path := compiled_path preset made
  have lang : c.Language := ⟨hs, t, w.events, path, (compileTrace?_source made).2.2.1⟩
  refine ⟨(release_bounds preset lang).2.1, (MemorySnapshot.openPatch?_isSome ..).mpr ?_⟩
  have live := path.1.1.endpoint_support (endpoint := t) (by simp)
  change (t.sail.memory.supportBelow (2^48)).card + 125 ≤ c.limits.boundaryBytes at live
  apply (MemorySnapshot.changes_length_le_support ..).trans
  exact Nat.add_le_add_left (Nat.le_sub_of_add_le live) _

end SP1Clean.Export.BootChangeCheck
