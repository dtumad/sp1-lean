module

public import SP1Clean.Proofs.Completeness.MixedMemoryRecords
public import SP1Clean.Proofs.Completeness.MixedMemoryPosts

/-! # Both physical Memory records of each generated HINT_READ word

The prior and post retain their upper and lower clock limbs, aligned address, and old and
new words. The two physical handler variants partition the actual stream occurrences.
-/

public section

open Clean

namespace SP1Clean.TraceGen.MixedMemoryHistory
open Circuit Air.Flat Semantics Machine FormalModel.Shard Channels Soundness

private theorem packed_value (v : Word SP1Field) (bound : Word.isU64 v) :
    Word.ofNat (p := SP1Prime) v.toBitVec64.toNat = v := by
  apply Word.eq_of_toBitVec64_eq (Word.isU64_ofNat _) bound
  rw [Word.toBitVec64_ofNat,BitVec.ofNat_toNat,BitVec.setWidth_eq]

/-- Both complete canonical Memory payloads on a generated HINT_READ physical row. -/
theorem word_entries {request : HintReadTransfers.Request} {j : ℕ} {f g : AccessFrontier}
    {s t : SailState} {store : HintQueue.Store} {entry : HintReadTransfers.WordEntry}
    (phase : activeClockPhase request.clock) (span : HintReadSpan.Domain request.address request.bytes.length)
    (pos : j < HintQueue.wordCount request.bytes) (atWord : request.WordAt j f g s t store)
    (found : (request.rows f s)[j]? = some entry) :
    let a := hint entry.2
    a.pulledEntry.toMemoryMsg = entry.2.1.ram.prior ∧ a.pushedEntry.toMemoryMsg = entry.2.1.ram.pushed := by
  have fields := hint_word_endpoints span pos atWord found
  obtain ⟨actual,_,_,_,_,stamp,_⟩ := atWord
  cases Option.some.inj (actual.symm.trans found)
  let dest := request.destination j
  let old := (ramWord64? s (BitVec.ofNat 64 dest)).getD 0
  let r := request.wordRow j (f (.ram (request.cell j))) old
  let a := hint r
  have key : a.loc.busAddress = dest := fields.2.1
  have prev : a.previous = f (.ram (request.cell j)) := stamp
  have curr : a.current = request.clock + 1 := fields.2.2.2.2.2.2
  have pv : Word.ofNat (p := SP1Prime) a.pulled.toNat = r.1.ram.prior.value := packed_value _ (Word.isU64_ofBitVec64 _)
  have nv : Word.ofNat (p := SP1Prime) a.pushed.toNat = r.1.ram.pushed.value := packed_value _ (Word.isU64_ofBitVec64 _)
  have win := phase.window
  change request.clock % 2^24 + 4 < 2^24 at win
  have hi : (request.clock+1)/2^24 = request.clock/2^24 := by omega
  have lo : (request.clock+1)%2^24 = request.clock%2^24 + 1 := by omega
  change a.pulledEntry.toMemoryMsg = r.1.ram.prior ∧ a.pushedEntry.toMemoryMsg = r.1.ram.pushed
  constructor
  · simp only [MemoryHistoryAccess.pulledEntry,MemoryHistoryAccess.busAddress,MemRecordEntry.toMemoryMsg,prev,key,pv]
    rfl
  · simp only [MemoryHistoryAccess.pushedEntry,MemoryHistoryAccess.busAddress,MemRecordEntry.toMemoryMsg,curr,key,nv,hi,lo,Nat.cast_add,Nat.cast_one]
    congr 1
    · change (((request.clock/2^24 : Nat) : SP1Field)) = (cpuStateCols (p := SP1Prime) request.clock 0).clk_high
      rw [cpuStateCols_clk_high,Nat.shiftRight_eq_div_pow]
    · exact congrArg (· + 1) (clkLow_eq request.clock 0).symm

/-- The table's chronological input contains only the genuine, two-sided Memory records
of HINT_READ, including the final write for empty input. -/
theorem hint_entries {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    (entry : HintReadTransfers.WordEntry) (used : entry ∈ HintReadTransfers.history image source events) :
    let a := hint entry.2
    a.pulledEntry.toMemoryMsg = entry.2.1.ram.prior ∧ a.pushedEntry.toMemoryMsg = entry.2.1.ram.pushed := by
  obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp used
  have atEvent := List.getElem?_eq_getElem i.isLt (l := events)
  generalize events[i] = event at atEvent
  cases event with
  | ordinary => rw [HintReadTransfers.rowsAt?,atEvent] at inside; contradiction
  | syscall call =>
    by_cases read : call.rawCode = SyscallKind.hintRead.code
    · obtain ⟨before,after,f,cursor,final,bytes,rest,tail,reached,_,stored,_,node,_,_,_,_,clock,span,words⟩ :=
        HintReadTransfers.of_admissibleExecution run atEvent read
      obtain ⟨before',_,_,_,prefixAt,_,_,_,phase,_,_⟩ := admissibleExecution_syscall_from_prefix run atEvent
      cases Option.some.inj (prefixAt.symm.trans reached)
      let req : HintReadTransfers.Request := ⟨call.clock,cursor.2,call.arg1.toNat,bytes⟩
      have grouped : HintReadTransfers.rowsAt? image source events i.val = some (req.rows f before.sail) := by
        rw [HintReadTransfers.rowsAt?,atEvent]
        simp [read,reached,stored,node,req]
      rw [grouped,Option.getD_some] at inside
      obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp inside
      have pos := (List.getElem?_eq_some_iff.mp found).1
      rw [HintReadTransfers.Request.rows_length] at pos
      exact word_entries (show activeClockPhase call.clock from clock ▸ phase) span pos (words j pos) found
    · rw [HintReadTransfers.rowsAt?,atEvent] at inside
      simp [read] at inside

/-- On the actual pair of physical word tables, the active pull and post multisets agree
with the canonical two-sided messages in the mixed chronological stream. -/
theorem hint_ledgers {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    (data : ProverData SP1Field) (fit : ∀ last, WitnessGeneration.demandHeight (HintReadTransfers.selected last (HintReadTransfers.history image source events)).length ≤ UInt64.size) :
    let h := HintReadTransfers.history image source events
    let messages (last : Bool) := typedTableInteractionsWith (HintReadTransfers.wordTable last h data (fit last)) memoryChannel
    (consumedMessages (messages false) ++ consumedMessages (messages true)).Perm (h.map (fun e => (hint e.2).pulledEntry.toMemoryMsg)) ∧
    (producedMessages (messages false) ++ producedMessages (messages true)).Perm (h.map (fun e => (hint e.2).pushedEntry.toMemoryMsg)) := by
  obtain ⟨pull,push⟩ := hint_tables_memory run data fit
  exact ⟨pull.trans (.of_eq (List.map_congr_left (fun e used => (hint_entries run e used).1.symm))),
    push.trans (.of_eq (List.map_congr_left (fun e used => (hint_entries run e used).2.symm)))⟩

end SP1Clean.TraceGen.MixedMemoryHistory
