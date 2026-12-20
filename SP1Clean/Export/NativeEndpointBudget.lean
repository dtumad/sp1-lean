module

public import SP1Clean.Export.NativeShardSoundness

/-! # Which resource ceilings the endpoint-only public checker can distinguish

For the observer and commitment installation, the public resource checker measures the two
snapshots and elapsed time. The event charge of a snapshot is zero. This pinpoints the
additional work a physical event-count protocol must authenticate.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard
open Air.Flat Semantics Machine FormalModel.Shard

private theorem endpoint_events (s : ExecutionSnapshot) (limits : ResourceLimits) (events : ℕ) :
    s.resources.Fits {limits with events} ↔ s.resources.Fits limits := by
  constructor <;> intro fits kind <;> cases kind <;> first | exact Nat.zero_le _ | exact fits _

/-- Altering just the public event ceiling leaves the endpoint-only 118-table raw statement
unchanged at every physical height vector and header. -/
theorem endpoint_statement_events (ctx : InstalledAssembly.Context) (n : ℕ) (header : SP1PublicIO SP1Field) (heights : List ℕ) :
    (assembly {ctx with limits.events := n}).Statement .logUp header heights ↔
      (assembly ctx).Statement .logUp header heights := by
  rw [statement_iff,statement_iff]
  change (_ ∧ _ ∧ ResourceBoundary.Bounds {ctx.limits with events := n} ctx.source ctx.target ∧ _) ↔
    (_ ∧ _ ∧ ResourceBoundary.Bounds ctx.limits ctx.source ctx.target ∧ _)
  simp only [ResourceBoundary.Bounds,endpoint_events]
  rfl

/-- For any accepted nonempty local segment, setting the event ceiling to zero preserves
its very same raw statement while excluding every semantic execution between those clocks. -/
theorem zero_event_obstruction (ctx : InstalledAssembly.Context) {header : SP1PublicIO SP1Field} {heights : List ℕ}
    (advances : ctx.source.clock < ctx.target.clock) (accepted : (assembly ctx).Statement .logUp header heights) :
    (assembly {ctx with limits.events := 0}).Statement .logUp header heights ∧
      ¬∃ events, ReleaseStatementExecution {ctx.limits with events := 0} SP1Prime ctx.commitments ctx.image ctx.source ctx.target events := by
  refine ⟨(endpoint_statement_events ctx 0 header heights).mpr accepted,?_⟩
  rintro ⟨events,run⟩
  have small : events.length ≤ 0 := run.1.1.work.1
  obtain rfl : events = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)
  have same := run.1.1.1.clock
  simp only [List.map_nil,List.sum_nil,Nat.add_zero] at same
  omega

end SP1Clean.Export.NativeShard
