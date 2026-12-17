module

public import SP1Clean.Proofs.Completeness.MixedCommitPublicHistory
import ToClean.Air.MessageFilter

/-! # Historical PublicValues balance of the original ECALL and commitment-bank tables -/

public section

namespace SP1Clean.TraceGen

open Circuit Air.Flat Channels Machine Semantics FormalModel.Shard CommitBanks WitnessGeneration

private theorem disabled (r : SyscallInstrsChip.Inputs SP1Field) (primary : r.is_commit.result = 0)
    (deferred : r.is_commit_deferred.result = 0) (msg : Array SP1Field) :
    balanceOf (MixedSyscallTable.publicPulls r) msg = 0 := by
  simp only [MixedSyscallTable.publicPulls,primary,deferred,mul_zero,balanceOf_cons,Channel.pulledIfValue,
    Interaction.signedMult,neg_zero,show balanceOf ([] : List (Interaction SP1Field)) msg = 0 from rfl]
  repeat rw [ite_self,zero_add]

private def row (c : MixedCompiledRow) := (c.syscallInput? (p := SP1Prime)).toList.flatMap MixedSyscallTable.publicPulls
private def selected (d : Bool) (e : ExecutionEvent) := (select d e).toList.flatMap callPulls

private theorem contribution {image : ProgramImage} {s t : ExecutionState} {c : CoreSyscallEvent}
    (step : ExecutionStep (policy SP1Prime image) image.program s (.syscall c) t) (f : AccessFrontier) (msg : Array SP1Field) :
    balanceOf (MixedSyscallTable.publicPulls (syscallInstruction f c)) msg =
      balanceOf (selected false (.syscall c)) msg + balanceOf (selected true (.syscall c)) msg := by
  obtain ⟨k,code⟩ : ∃ k : SyscallKind, c.rawCode = k.code := by
    cases step with
    | syscall ran =>
      obtain ⟨_,exec,_,_,_,_,_,rfl⟩ := HostState.step_observations ran
      exact ⟨exec.kind,rfl⟩
  have distinct : (bankKind false).code ≠ (bankKind true).code := by decide
  by_cases primary : c.rawCode = (bankKind false).code
  · have secondary := fun (h : c.rawCode = (bankKind true).code) => distinct (primary.symm.trans h)
    simp only [selected,select,ite_eq_left primary,ite_eq_right secondary,Option.toList_some,Option.toList_none,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,callPulls_eq,show balanceOf ([] : List (Interaction SP1Field)) msg = 0 from rfl,add_zero]
  by_cases deferred : c.rawCode = (bankKind true).code
  · simp only [selected,select,ite_eq_right primary,ite_eq_left deferred,Option.toList_some,Option.toList_none,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,callPulls_eq,show balanceOf ([] : List (Interaction SP1Field)) msg = 0 from rfl,zero_add]
  have neither : c.syscallId ≠ SyscallInstrsChip.commitCode ∧ c.syscallId ≠ SyscallInstrsChip.commitDeferredCode := by
    unfold CoreSyscallEvent.syscallId
    rw [code] at primary deferred ⊢
    cases k <;> first | decide | exact False.elim (primary rfl) | exact False.elim (deferred rfl)
  obtain ⟨a,b⟩ := syscallInstruction_commit_selectors f c
  rw [disabled _ (a.trans (ite_eq_right neither.1)) (b.trans (ite_eq_right neither.2))]
  simp only [selected,select,ite_eq_right primary,ite_eq_right deferred,Option.toList_none,List.flatMap_nil,
    show balanceOf ([] : List (Interaction SP1Field)) msg = 0 from rfl,add_zero]

/-- Only the two commitment kinds contribute signed historical reads in the original
ECALL table. Its physical height still includes seven occurrences for every ECALL and padding row. -/
theorem MixedSyscallTable.public_signed {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} (run : AdmissibleExecution limits SP1Prime image source target events)
    {compiled : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some compiled)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) (msg : Array SP1Field) :
    balanceOf ((table compiled data hint fit).interactionsWith publicValuesChannel.toRaw) msg =
      balanceOf ((calls false events).flatMap callPulls) msg + balanceOf ((calls true events).flatMap callPulls) msg := by
  obtain ⟨_,rr,length⟩ := admissibleExecution_routeMixedRows run
  cases Option.some.inj (rr.symm.trans routed)
  have paired : List.Forall₂ (fun e c => balanceOf (row c) msg =
      balanceOf (selected false e) msg + balanceOf (selected true e) msg) events compiled := by
    apply List.forall₂_of_length_eq_of_get length.symm
    intro i present _
    change balanceOf (row compiled[i]) msg = balanceOf (selected false events[i]) msg + balanceOf (selected true events[i]) msg
    have atCut := List.getElem?_eq_getElem present
    cases kind : events[i] with
    | ordinary =>
      rw [kind] at atCut
      obtain ⟨_,_,_,_,_,_,_,_,_,atRow⟩ := routeMixedRows?_at routed atCut
      rw [(List.getElem?_eq_some_iff.mp atRow).2]
      exact (zero_add (0 : SP1Field)).symm
    | syscall call =>
      rw [kind] at atCut
      obtain ⟨_,f,_,_,_,atRow⟩ := routeMixedRows?_at routed atCut
      obtain ⟨_,_,_,_,_,step,_⟩ := admissibleExecution_syscall_from_prefix run atCut
      rw [(List.getElem?_eq_some_iff.mp atRow).2]
      simpa only [row,MixedCompiledRow.syscallInput?,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
        contribution step f msg
  have sums {es cs} (pairs : List.Forall₂ (fun e c => balanceOf (row c) msg =
      balanceOf (selected false e) msg + balanceOf (selected true e) msg) es cs) :
      balanceOf (cs.flatMap row) msg = balanceOf (es.flatMap (selected false)) msg + balanceOf (es.flatMap (selected true)) msg := by
    induction pairs with
    | nil => exact (zero_add (0 : SP1Field)).symm
    | cons eq _ ih => simp only [List.flatMap_cons,balanceOf_append,eq,ih]; ac_rfl
  have pad (n : ℕ) : balanceOf ((List.replicate n padding).flatMap publicPulls) msg = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.flatMap_cons,balanceOf_append,disabled _ rfl rfl,ih,zero_add]
  rw [public_ledger,inputs,List.flatMap_append,balanceOf_append,pad,add_zero]
  simp only [calls,List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  exact sums paired

/-- All historical reads and writes balance on the physical ECALL table and sixteen
actual guarded commitment lanes of the same mixed execution. -/
theorem publicValues_balanced {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} (run : AdmissibleExecution limits SP1Prime image source target events)
    {compiled : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some compiled)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (syscallFit) (rows : Bool → List Entry)
    (built : ∀ d, rows? d 0 (source.host.bank d) (calls d events) = some (rows d))
    (fit : ∀ d slot, demandHeight (lane slot (rows d)).length ≤ UInt64.size) :
    let banks := fun d => (List.finRange 8).flatMap fun slot => (laneTable d slot (rows d) data (fit d slot)).interactionsWith publicValuesChannel.toRaw
    LogUpBalanced (((MixedSyscallTable.table compiled data hint syscallFit).interactionsWith publicValuesChannel.toRaw ++ banks false) ++ banks true) := by
  intro banks msg
  have paired (d : Bool) : balanceOf (banks d) msg + balanceOf ((calls d events).flatMap callPulls) msg = 0 := by
    rw [← balanceOf_append]
    exact public_history_balanced run d (built d) data (fit d) msg
  rw [balanceOf_append,balanceOf_append,MixedSyscallTable.public_signed run routed]
  calc
    _ = (balanceOf (banks false) msg + balanceOf ((calls false events).flatMap callPulls) msg) +
        (balanceOf (banks true) msg + balanceOf ((calls true events).flatMap callPulls) msg) := by ac_rfl
    _ = 0 := by rw [paired,paired,zero_add]

end SP1Clean.TraceGen
