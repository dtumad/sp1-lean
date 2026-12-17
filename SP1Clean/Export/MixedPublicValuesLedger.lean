module

public import SP1Clean.Export.WriteMixedHostTables
public import SP1Clean.Export.CheckedLedger
import SP1Clean.Proofs.Completeness.MixedPublicValues
public import SP1Clean.Proofs.Completeness.MixedCommitDeclarations

/-! # Physical PublicValues history and capacity on the mixed compiler's own tables -/

public section

namespace SP1Clean.Export.WriteMixedHostTables

open Circuit Air.Flat Channels Semantics Machine TraceGen FormalModel.Shard Soundness WitnessGeneration

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (ResourceLimits.native SP1Prime) SP1Prime image source target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field)

/-- Every historical publication of a single bank in the physical order of its eight lanes. -/
@[expose] noncomputable def publicBankLedger (d : Bool) :=
  (List.finRange 8).flatMap fun slot => (table run.1 data (.bank d (some slot))).interactionsWith publicValuesChannel.toRaw

/-- The historical PublicValues ledger of the physical ECALL table and both generated banks. -/
@[expose] noncomputable def historicalLedger :=
  let cpu := MixedSyscallTable.table mixed data hint (WriteMixedSourceTables.heights run routed).ecall
  (cpu.interactionsWith publicValuesChannel.toRaw ++ publicBankLedger run data false) ++ publicBankLedger run data true

/-- The signed PublicValues sums vanish on the compiler's ECALL and bank tables. -/
theorem historicalLedger_balanced : LogUpBalanced (historicalLedger run routed data hint) :=
  publicValues_balanced run.1 routed data hint _ (bankRows run.1) (bankRows_eq run.1) (bankLaneFits run.1)

private theorem bank_length (d : Bool) : (publicBankLedger run data d).length =
    (if d then 2 else 5) * CommitBanks.declarationSites (bankRows run.1 d) := by
  let rows := bankRows run.1 d
  change ((List.finRange 8).flatMap fun slot =>
    (CommitBanks.laneTable d slot rows data (bankLaneFits run.1 d slot)).interactionsWith publicValuesChannel.toRaw).length = _
  simp only [List.length_flatMap,CommitBanks.lane_public_occurrences,guardedRows_length,List.sum_map_mul_left]
  rfl

/-- Number of physical ECALL and bank sites selected by the two schedulers. -/
@[expose] def historicalSites (mixed : List MixedCompiledRow) : ℕ :=
  7 * demandHeight (mixed.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).length +
    5 * CommitBanks.declarationSites (bankRows run.1 false) + 2 * CommitBanks.declarationSites (bankRows run.1 true)

/-- Complete occurrence count, including every disabled selector on active rows and every
physical padding row at the ECALL and per-lane demand heights. -/
theorem historicalLedger_length : (historicalLedger run routed data hint).length = historicalSites run mixed := by
  simp only [historicalLedger,List.length_append,MixedSyscallTable.public_occurrences,MixedSyscallTable.input_height,bank_length]
  rfl

private def syscall? : ExecutionEvent → Option CoreSyscallEvent
  | .ordinary => none
  | .syscall c => some c

private theorem syscall_ticks (es : List ExecutionEvent) :
    264 * (es.filterMap syscall?).length ≤ (es.map ExecutionEvent.duration).sum := by
  induction es with
  | nil => decide
  | cons e rest ih =>
    cases e <;> simp only [List.filterMap_cons,syscall?,List.length_cons,List.map_cons,List.sum_cons,
      ExecutionEvent.duration_syscall,ExecutionEvent.duration_ordinary] <;> omega

/-- The native tick budget bounds the full historical ledger to at most 1,525,200 sites. -/
theorem historicalLedger_capacity : (historicalLedger run routed data hint).length ≤ 1525200 := by
  rw [historicalLedger_length,historicalSites]
  have ticks := run.1.2.2.1 .ticks
  rw [run.1.1.2.resources_ticks] at ticks
  change (events.map ExecutionEvent.duration).sum ≤ 2^24 at ticks
  obtain ⟨_,built,cert⟩ := admissibleExecution_syscallInputs run.1
  cases Option.some.inj (built.symm.trans routed)
  have eq : (events.filterMap syscall?).length = (mixed.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).length := by
    have select : syscall? = (fun | .syscall c => some c | .ordinary => none) := by funext e; cases e <;> rfl
    rw [select]
    exact cert.length_eq
  have ecall := (syscall_ticks events).trans ticks
  rw [eq] at ecall
  have cpu := (demandHeight_bounds (mixed.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).length).2
  have calls := (CommitBanks.calls_ticks events).trans ticks
  have bank (d : Bool) : CommitBanks.declarationSites (bankRows run.1 d) ≤ 2 * (CommitBanks.calls d events).length := by
    rw [← (CommitBanks.rows_origins (bankRows_eq run.1 d)).length_eq]
    exact CommitBanks.declarationSites_le_twice _
  have primary := bank false
  have deferred := bank true
  omega

/-- The generated history satisfies the complete LogUp contract at its exact physical site count. -/
theorem historicalLedger_checked : CheckedLedger (historicalLedger run routed data hint) (historicalSites run mixed) := by
  have size := historicalLedger_length run routed data hint
  exact CheckedLedger.of_size_lt size (size ▸ (historicalLedger_capacity run routed data hint).trans_lt (by decide))
    (historicalLedger_balanced run routed data hint)

end SP1Clean.Export.WriteMixedHostTables
