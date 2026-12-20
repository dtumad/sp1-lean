module

public import SP1Clean.Proofs.Completeness.MixedCommitPublicPayloads
import SP1ToMathlib.ListChronology
import ToClean.Air.GuardedLedger

/-! # Signed historical values of every generated commitment-bank lane -/

public section

open Clean

namespace SP1Clean.TraceGen.CommitBanks

open Circuit Air.Flat Channels Machine Semantics FormalModel.Shard HostCommitChip WitnessGeneration

/-- The historical PublicValues pulls of the CPU event, including its disabled sites. -/
@[expose] def callPulls (c : CoreSyscallEvent) : List (Interaction SP1Field) :=
  MixedSyscallTable.publicPulls (syscallInstruction AccessFrontier.initial c)

/-- The previous register timestamps do not affect the event's seven PublicValues messages. -/
theorem callPulls_eq (f : AccessFrontier) (c : CoreSyscallEvent) :
    MixedSyscallTable.publicPulls (syscallInstruction f c) = callPulls c := rfl

private theorem call_arguments_bounded {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} (run : AdmissibleExecution limits SP1Prime image source target events)
    {d : Bool} {c : CoreSyscallEvent} (mem : c ∈ calls d events) :
    c.rawCode = (bankKind d).code ∧ c.arg2.toNat < 2 ^ 32 := by
  obtain ⟨e,_,sel⟩ := List.mem_filterMap.mp mem
  obtain ⟨_,code⟩ := (select_iff d e c).mp sel
  obtain ⟨_,_,spec,_⟩ := call_valid run d mem
  have fits := spec.2.2.2.2
  rw [arg2_field, ← Word.toBitVec64_toNat (Word.isU64_ofBitVec64 _), Word.toBitVec64_ofBitVec64] at fits
  exact ⟨code,by cases d <;> first | exact fits | exact fits.trans_le (Nat.min_le_right SP1Prime (2^32))⟩

private def messages (d : Bool) (r : Entry) := publicMessages d r.1 r.2

private theorem active_payloads {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} (run : AdmissibleExecution limits SP1Prime image source target events)
    (d : Bool) {rows : List Entry} (built : rows? d 0 (source.host.bank d) (calls d events) = some rows) :
    ((calls d events).flatMap callPulls).filter (fun i => decide (i.mult ≠ 0)) =
      (rows.flatMap (messages d)).map publicValuesChannel.pulledValue := by
  have population := rows_population built
  have atRows : List.Forall₂ (fun (r : Entry) c =>
      (callPulls c).filter (fun i => decide (i.mult ≠ 0)) = (messages d r).map publicValuesChannel.pulledValue) rows (calls d events) := by
    apply List.forall₂_of_length_eq_of_get population.length_eq
    intro i hr hc
    obtain ⟨index,prior,made⟩ := population.get hr hc
    obtain ⟨code,bound⟩ := call_arguments_bounded run (List.getElem_mem hc)
    unfold messages
    rw [made]
    exact syscall_public_payloads .initial d _ _ _ code index bound
  suffices general : ∀ {rs cs}, List.Forall₂ (fun (r : Entry) c =>
      (callPulls c).filter (fun i => decide (i.mult ≠ 0)) = (messages d r).map publicValuesChannel.pulledValue) rs cs →
      ((cs.flatMap callPulls).filter (fun i => decide (i.mult ≠ 0))) = (rs.flatMap (messages d)).map publicValuesChannel.pulledValue from general atRows
  intro rs cs pairs
  induction pairs with
  | nil => rfl
  | cons eq _ ih => rw [List.flatMap_cons,List.filter_append,eq,ih,List.flatMap_cons,List.map_append]

private theorem lane_sum (d : Bool) (slot : Fin 8) (rows : List Entry) (data : ProverData SP1Field) (fit) (msg : Array SP1Field) :
    balanceOf ((laneTable d slot rows data fit).interactionsWith publicValuesChannel.toRaw) msg =
      balanceOf (((rows.filter (fun r => decide (r.1 = slot))).flatMap (messages d)).map publicValuesChannel.pushedValue) msg := by
  rw [lane_public_ledger,guardedRows_balanceOf _ _ _ ?_,lane_eq_filter,List.flatMap_map,List.map_flatMap]
  · apply congrArg (balanceOf · msg)
    apply List.flatMap_congr
    intro r selected
    obtain rfl := of_decide_eq_true (List.mem_filter.mp selected).2
    rfl
  · let payloads := publicMessages d slot (0 : RowInput SP1Field).1
    change balanceOf (payloads.map (publicValuesChannel.pushedIfValue 0)) msg = 0
    induction payloads with
    | nil => rfl
    | cons _ rest ih =>
      rw [List.map_cons,balanceOf_cons,ih]
      simp only [Channel.pushedIfValue,Interaction.signedMult,add_zero]
      exact ite_self 0

/-- The eight physical lane ledgers balance every historical read of this bank's
selected calls. Repeated writes and every original padding site are included. -/
theorem public_history_balanced {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} (run : AdmissibleExecution limits SP1Prime image source target events)
    (d : Bool) {rows : List Entry} (built : rows? d 0 (source.host.bank d) (calls d events) = some rows)
    (data : ProverData SP1Field) (fit : ∀ slot : Fin 8, demandHeight (lane slot rows).length ≤ UInt64.size) :
    LogUpBalanced (((List.finRange 8).flatMap fun slot => (laneTable d slot rows data (fit slot)).interactionsWith publicValuesChannel.toRaw) ++
      (calls d events).flatMap callPulls) := by
  intro msg
  have grouped (slots : List (Fin 8)) : balanceOf (slots.flatMap fun slot =>
      (laneTable d slot rows data (fit slot)).interactionsWith publicValuesChannel.toRaw) msg =
      balanceOf (((slots.flatMap fun slot => rows.filter fun r => decide (r.1 = slot)).flatMap (messages d)).map publicValuesChannel.pushedValue) msg := by
    induction slots with
    | nil => rfl
    | cons slot rest ih => simp only [List.flatMap_cons,List.flatMap_append,List.map_append,balanceOf_append,lane_sum,ih]
  have perm := List.flatMap_filter_key_perm (List.finRange 8) rows Prod.fst (by decide) (by simp)
  have paired := publicValuesChannel.logUp_unit_of_perm (List.Perm.refl (rows.flatMap (messages d))) msg
  rw [balanceOf_append] at paired ⊢
  have signed := (balanceOf_filter_nonzero ((calls d events).flatMap callPulls) msg).symm.trans
    (congrArg (balanceOf · msg) (active_payloads run d built))
  rw [grouped,balanceOf_perm ((perm.flatMap_right (messages d)).map publicValuesChannel.pushedValue),signed]
  exact paired

end SP1Clean.TraceGen.CommitBanks
