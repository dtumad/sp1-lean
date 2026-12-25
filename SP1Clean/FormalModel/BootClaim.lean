module

public import SP1Clean.Semantics.Execution.CheckEventTape
public import SP1Clean.FormalModel.ShardRelease
public import SP1Clean.Math.SP1Field
public import SP1Clean.Semantics.Execution.RunToHalt

/-! # Public observations of a single boot-to-halt SP1 execution

The program image, ordered public hint prefix, external hook replies, resource limits,
exit code, output bytes and two commitment banks belong to the claim. Only the suffix
of the initial hint queue is supplied by the prover. Execution determines the complete
event tape and both endpoints.
-/

public section

namespace SP1Clean.FormalModel

open Semantics Machine Shard

/-- Public data for the bounded native guest language. -/
structure BootClaim where
  /-- Canonical program ROM, entry point and initial bytes. -/
  image : ProgramImage
  /-- Public hint prefix and request-bound external hook replies. -/
  publicInputs : HostInputs
  /-- Inclusive public budget for this execution. -/
  limits : ResourceLimits
  /-- Required HALT status. -/
  exitCode : BitVec 32
  /-- Exact bytes written to the public-values descriptor. -/
  output : Bytes
  /-- Declared word banks and their public presence flags. -/
  commitments : CommitmentStatement

namespace BootClaim

/-- Construct the canonical boot boundary with the supplied private suffix. -/
@[expose] def boot (c : BootClaim) (hints : List Bytes) : ExecutionSnapshot :=
  c.image.sparseBoot { c.publicInputs with hints := c.publicInputs.hints ++ hints }

/-- Compare the guest's exit, output bytes and two word banks. The public declaration flags
record the presence of each code in the authenticated calls. -/
@[expose] def observesCalls (c : BootClaim) (host : HostState) (calls : List CoreSyscallEvent) : Bool :=
  host.exitCode == some c.exitCode && host.io.publicOutput == c.output &&
    host.committed == c.commitments.committed && host.deferred == c.commitments.deferred &&
    calls.any (·.rawCode == SyscallKind.commit.code) == c.commitments.commit &&
    calls.any (·.rawCode == SyscallKind.commitDeferred.code) == c.commitments.commitDeferred

/-- Compare the public observations of the supplied semantic execution. -/
@[expose] def observes (c : BootClaim) (host : HostState) (events : List ExecutionEvent) : Bool :=
  c.observesCalls host (events.filterMap ExecutionEvent.syscall?)

/-- Any ordering of the complete physical call inventory gives the same public observations. -/
theorem observesCalls_perm (c : BootClaim) (host : HostState) {calls : List CoreSyscallEvent}
    {events : List ExecutionEvent} (same : calls.Perm (events.filterMap ExecutionEvent.syscall?)) :
    c.observesCalls host calls = c.observes host events := by
  simp only [observes,observesCalls,same.any_eq]

theorem observes_halted {c : BootClaim} {host : HostState} {events : List ExecutionEvent}
    (obs : c.observes host events = true) : host.exitCode.isSome := by
  simp only [observes, observesCalls, Bool.and_eq_true, beq_iff_eq] at obs
  rw [obs.1.1.1.1.1]
  rfl

/-- A language over public claims, defined directly on the existing Sail/PolyFun path. -/
@[expose] def Executes (c : BootClaim) (hints : List Bytes) : Prop :=
  ∃ target events, ReleaseStatementExecution c.limits SP1Prime c.commitments c.image (c.boot hints) target events ∧
    c.observes target.host events = true

/-- A public claim is true when some private hint suffix realizes it. -/
@[expose] def Language (c : BootClaim) : Prop := ∃ hints, c.Executes hints

/-- Discover the complete local trace using only the public budget and external inputs. -/
@[expose] def run? (c : BootClaim) (hints : List Bytes) : Option (List ExecutionEvent × ExecutionSnapshot) :=
  (c.boot hints).runToHalt? (policy SP1Prime c.image) c.image.program c.limits.events

end BootClaim
end SP1Clean.FormalModel
