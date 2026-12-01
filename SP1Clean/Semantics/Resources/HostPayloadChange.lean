module

public import SP1Clean.Semantics.Host.WriteDescriptor
public import SP1Clean.Semantics.Resources.ExecutionResources

/-! # Host contributions to the complete boundary byte count

Only variable-length data changes the encoded size of a host state. A hook moves its
request and buffers between two parts of that state, consuming the single length word
of the pending reply's buffer list. HINT_READ consumes the unpadded queue item.
-/

@[expose] public section

namespace SP1Clean.Semantics
open Machine Soundness.Target

/-- The retired event consumes and produces these numbers of encoded bytes.
Keeping the two sides in naturals also describes a change that reduces the payload. -/
structure PayloadChange where
  /-- Bytes removed from the complete encoded host state. -/
  consumed : ℕ
  /-- Bytes added to the complete encoded host state. -/
  produced : ℕ
deriving DecidableEq, Repr

/-- The WRITE dispatcher's contribution given the observed x12 byte count. -/
def WriteRoute.payloadChange (length : ℕ) : WriteRoute → PayloadChange
  | .stdout | .stderr | .publicValues => ⟨0, length⟩
  | .hint => ⟨0, 8 + length⟩
  | .hook _ => ⟨8, 0⟩
  | .ignored => ⟨0, 0⟩

/-- Each released WRITE route accounts for the entire change to the host payload,
including hooks returning zero or many buffers. -/
theorem WriteRoute.Effect.payload_balance {route : WriteRoute} {source target : HostState}
    {bytes : Bytes} (effect : route.Effect source bytes target) :
    target.payloadCost + (route.payloadChange bytes.length).consumed =
      source.payloadCost + (route.payloadChange bytes.length).produced := by
  cases route with
  | hook fd =>
    obtain ⟨hints, rest, replies, rfl⟩ := effect
    simp only [HostState.payloadCost, replies, WriteRoute.payloadChange, hintPayloadCost,
      HookReply.payloadCost, HookRequest.payloadCost, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, List.map_nil, List.sum_nil]
    omega
  | stdout | stderr | publicValues | hint | ignored =>
    subst target
    simp [HostState.payloadCost, WriteRoute.payloadChange, hintPayloadCost, bytePayloadCost,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Read the encoded host-size change from the executed call and the same machine
observations used by the interpreter. -/
def HostExecution.hostPayloadChange? (execution : HostExecution) (context : HostReadContext) :
    Option PayloadChange :=
  match execution.kind with
  | .write => (context.register 12).map fun length =>
      (WriteRoute.ofDescriptor execution.arg1).payloadChange length.toNat
  | .hintRead => some ⟨8 + execution.arg2.toNat, 0⟩
  | _ => some ⟨0, 0⟩

/-- Every successful host call supplies its own size change. Both sides refer to
the complete host state, including the pending replies and recorded requests. -/
theorem HostState.run_payload_balance {host : HostState} {policy : HostPolicy}
    {context : HostReadContext} {execution : HostExecution} (ran : host.run policy context = some execution) :
    ∃ change, execution.hostPayloadChange? context = some change ∧
      execution.effect.state.payloadCost + change.consumed = host.payloadCost + change.produced := by
  have effect := ((host.run_eq_some_iff policy context execution).mp ran).2.2.2.2.2
  cases kind : execution.kind with
  | write =>
    rw [kind] at effect
    obtain ⟨length, bytes, next, x12, read, written, applied⟩ := (host.execute_write_iff ..).mp effect
    have size := ((context.readGuest?_eq_some_iff ..).mp read).2.2.1
    refine ⟨(WriteRoute.ofDescriptor execution.arg1).payloadChange length.toNat, by simp only [HostExecution.hostPayloadChange?, kind, x12, Option.map_some], ?_⟩
    rw [applied, ← size]
    exact ((WriteRoute.effect_iff ..).mpr written).payload_balance
  | hintRead =>
    rw [kind] at effect
    obtain ⟨bytes, rest, hints, size, _, _, applied⟩ := (host.execute_hintRead_iff ..).mp effect
    refine ⟨⟨8 + execution.arg2.toNat, 0⟩, by simp only [HostExecution.hostPayloadChange?, kind], ?_⟩
    rw [applied, ← size]
    simp only [HostState.payloadCost, hintPayloadCost, hints, List.map_cons, List.sum_cons, bytePayloadCost]
    omega
  | enterUnconstrained | hintLength | verifyProof | halt | commit | commitDeferred =>
    rw [kind] at effect
    simp only [HostState.executeKind] at effect
    try split_ifs at effect
    all_goals
      have applied := (Option.some.inj effect).symm
      exact ⟨⟨0, 0⟩, by simp [HostExecution.hostPayloadChange?, kind], by simp only [applied, HostState.payloadCost]⟩

/-- Observe the change from the same register and guest-memory interface as the host interpreter. -/
def HostState.eventPayloadChange? (host : HostState) (policy : HostPolicy) (context : HostReadContext) :
    ExecutionEvent → Option PayloadChange
  | .ordinary => some ⟨0, 0⟩
  | .syscall _ => do
    let execution ← host.run policy context
    execution.hostPayloadChange? context

/-- The host contribution at the actual incoming Sail state. -/
noncomputable def ExecutionState.hostPayloadChange? (source : ExecutionState) (policy : HostPolicy) :
    ExecutionEvent → Option PayloadChange :=
  source.host.eventPayloadChange? policy (.ofSail source.sail)

/-- An executable snapshot computes precisely the same contribution as its realization. -/
theorem ExecutionSnapshot.hostPayloadChange_realize (source : ExecutionSnapshot) (policy : HostPolicy)
    (event : ExecutionEvent) :
    source.host.eventPayloadChange? policy source.sail.readContext event =
      source.realize.hostPayloadChange? policy event := by
  rw [source.sail.readContext_eq]
  rfl

/-- The complete semantic retirement supplies the exact change without a separate
host trace or any caller-provided accounting data. -/
theorem ExecutionStep.hostPayload_balance {policy : HostPolicy} {program : GuestProgram}
    {source target : ExecutionState} {event : ExecutionEvent} (step : ExecutionStep policy program source event target) :
    ∃ change, source.hostPayloadChange? policy event = some change ∧
      target.host.payloadCost + change.consumed = source.host.payloadCost + change.produced := by
  cases step with
  | ordinary => exact ⟨⟨0, 0⟩, rfl, rfl⟩
  | syscall success =>
    obtain ⟨_, execution, _, _, ran, actual, _, _⟩ := HostState.step_observations success
    obtain ⟨change, found, balance⟩ := HostState.run_payload_balance ran
    exact ⟨change, by simpa only [ExecutionState.hostPayloadChange?, HostState.eventPayloadChange?, ran, bind, Option.bind_some] using found, by
      rw [← actual] at balance
      exact balance⟩

end SP1Clean.Semantics
