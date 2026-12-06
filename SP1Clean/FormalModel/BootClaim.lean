import SP1Clean.FormalModel.ShardRelease
import SP1Clean.Math.SP1Field
import SP1Clean.Semantics.Execution.RunToHalt

/-! # Public observations of a single boot-to-halt SP1 execution

The program image, ordered public hint prefix, external hook replies, resource limits,
exit code, output bytes and two commitment banks belong to the claim. Only the suffix
of the initial hint queue is supplied by the prover. Execution determines the complete
event tape and both endpoints.
-/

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
def boot (c : BootClaim) (hints : List Bytes) : ExecutionSnapshot :=
  c.image.sparseBoot { c.publicInputs with hints := c.publicInputs.hints ++ hints }

private def called (kind : SyscallKind) (events : List ExecutionEvent) : Bool :=
  events.any fun
    | .ordinary => false
    | .syscall e => e.rawCode == kind.code

/-- Compare bytes, actual commit banks and the presence of each kind of declaration. -/
def observes (c : BootClaim) (host : HostState) (events : List ExecutionEvent) : Bool :=
  host.exitCode == some c.exitCode && host.io.publicOutput == c.output &&
    host.committed == c.commitments.committed && host.deferred == c.commitments.deferred &&
    called .commit events == c.commitments.commit &&
    called .commitDeferred events == c.commitments.commitDeferred

theorem observes_halted {c : BootClaim} {host : HostState} {events : List ExecutionEvent}
    (obs : c.observes host events = true) : host.exitCode.isSome := by
  simp only [observes, Bool.and_eq_true, beq_iff_eq] at obs
  rw [obs.1.1.1.1.1]
  rfl

/-- A language over public claims, defined directly on the existing Sail/PolyFun path. -/
def Executes (c : BootClaim) (hints : List Bytes) : Prop :=
  ∃ target events, ReleaseStatementExecution c.limits SP1Prime c.commitments c.image (c.boot hints) target events ∧
    c.observes target.host events = true

/-- A public claim is true when some private hint suffix realizes it. -/
def Language (c : BootClaim) : Prop := ∃ hints, c.Executes hints

/-- Discover the complete local trace using only the public budget and external inputs. -/
def run? (c : BootClaim) (hints : List Bytes) : Option (List ExecutionEvent × ExecutionSnapshot) :=
  (c.boot hints).runToHalt? (policy SP1Prime c.image) c.image.program c.limits.events

end BootClaim
end SP1Clean.FormalModel
