module

public import SP1Clean.Semantics.Host.WriteDescriptor
public import SP1Clean.Semantics.Execution.ExecutionReplay

/-! # Remaining supplied hook replies at every cut of the complete host replay -/

@[expose] public section

namespace SP1Clean.Semantics
open Machine Soundness.Target

/-- A hook route consumes exactly one supplied reply, even if the request and returned list are empty. -/
def WriteRoute.consumesReply : WriteRoute → Bool
  | .hook _ => true
  | _ => false

/-- Identify a hook from the original full syscall code and released descriptor. -/
def consumesHookReply : ExecutionEvent → Bool
  | .ordinary => false
  | .syscall call => decide (call.rawCode = SyscallKind.write.code) && (WriteRoute.ofDescriptor call.arg1).consumesReply

private theorem effect_replies {route : WriteRoute} {before after : HostState} {bytes : Bytes}
    (effect : route.Effect before bytes after) :
    after.replies = before.replies.drop route.consumesReply.toNat := by
  cases route with
  | hook fd =>
    obtain ⟨_,_,replies,rfl⟩ := effect
    rw [replies]
    rfl
  | stdout | stderr | publicValues | hint | ignored => cases effect; rfl

private theorem executed_replies {host : HostState} {policy : HostPolicy} {context : HostReadContext}
    {kind : SyscallKind} {arg1 arg2 : BitVec 64} {effect : HostEffect}
    (success : host.executeKind policy context kind arg1 arg2 = some effect) :
    effect.state.replies = host.replies.drop (decide (kind.code = SyscallKind.write.code) &&
      (WriteRoute.ofDescriptor arg1).consumesReply).toNat := by
  cases kind with
  | write =>
    obtain ⟨_,bytes,after,_,_,written,rfl⟩ := (host.execute_write_iff ..).mp success
    simpa only [decide_true,Bool.true_and] using effect_replies ((WriteRoute.effect_iff host after arg1 bytes).mpr written)
  | hintRead =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := (host.execute_hintRead_iff ..).mp success
    rfl
  | enterUnconstrained | hintLength | verifyProof => cases success; rfl
  | halt | commit | commitDeferred =>
    simp only [HostState.executeKind] at success
    split_ifs at success
    all_goals cases success
    all_goals rfl

private theorem replayStep_replies {policy : HostPolicy} {program : GuestProgram} {a b : ExecutionState} {e : ExecutionEvent}
    (success : replayStep? policy program a e = some b) :
    b.host.replies = a.host.replies.drop (consumesHookReply e).toNat := by
  cases e with
  | ordinary =>
    simp only [replayStep?] at success
    split_ifs at success
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp success
    rfl
  | syscall call =>
    cases (replayHost?_eq_some_iff _ _ _ _ _).mp success with
    | syscall ran =>
      obtain ⟨pc,execution,_,_,run,hostEq,_,eventEq⟩ := HostState.step_observations ran
      have executed := ((a.host.run_eq_some_iff policy _ execution).mp run).2.2.2.2.2
      simpa only [hostEq,eventEq,consumesHookReply,HostExecution.toEvent] using executed_replies executed

/-- The actual paired replay drops precisely one incoming reply for every earlier hook WRITE.
All other seven ECALLs, the other WRITE routes, and every ordinary step preserve the queue. -/
theorem replayEvents?_hook_replies {policy : HostPolicy} {program : GuestProgram} {a b : ExecutionState} {events : List ExecutionEvent}
    (success : replayEvents? policy program a events = some b) :
    b.host.replies = a.host.replies.drop (events.countP consumesHookReply) := by
  induction events generalizing a with
  | nil => cases success; rfl
  | cons e events ih =>
    obtain ⟨middle,step,suffix⟩ := Option.bind_eq_some_iff.mp success
    rw [ih suffix,replayStep_replies step,List.drop_drop,List.countP_cons]
    cases consumesHookReply e <;> simp [Nat.add_comm]

end SP1Clean.Semantics
