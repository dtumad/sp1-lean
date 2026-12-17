module

public import SP1Clean.Export.ShardLocalMemory
public import SP1Clean.FormalModel.Contracts.StockGlobalInteraction

/-! # Global interactions of a native supervisor shard

MemoryLocal retains the lowest incoming and highest outgoing timestamp at each
address within a shard. The clock carried across a cut is the one written by the
stock tracer, including its register refresh. HINT_READ initializes its RAM words
at time zero outside MemoryLocal. Each admitted host code has a zero second byte,
so none of these eight calls adds a separate Syscall interaction.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload

open Semantics Machine TraceGen FormalModel.Shard FormalModel.StockMemoryLedger
open FormalModel.StockGlobalInteraction
open InstalledAssembly (Context SP1Field)

theorem supervisor_syscall_send_byte (kind : SyscallKind) :
    kind.code.extractLsb' 8 8 = 0 := by cases kind <;> decide

/-- Use the independently opened global initializers and finalizers on exactly the
same shards as their native MemoryLocal pairs. -/
@[expose] def shardInteractions? (image : ProgramImage) (shards : List (Context × List ExecutionEvent)) (chunks : List Rows) :
    Option (List Interactions) := do
  let locals ← localMemoryRows? image shards
  guard (locals.length = chunks.length)
  return List.zipWith ofMemory locals chunks

/-- Publish one pair of fields per record. Reject missing or surplus record templates. -/
private def publishRecords? : List Interactions → List (SP1PublicValues SP1Field) → Option (List (SP1PublicValues SP1Field))
  | [], [] => some []
  | i :: is, v :: vs => return (← i.publish? v) :: (← publishRecords? is vs)
  | _, _ => none

private theorem publishRecords?_self_iff (interactions : List Interactions) (records : List (SP1PublicValues SP1Field)) :
    publishRecords? interactions records = some records ↔ List.Forall₂ Interactions.Realizes interactions records := by
  induction interactions generalizing records with
  | nil => cases records <;> simp [publishRecords?]
  | cons i is ih =>
    cases records with
    | nil => simp [publishRecords?]
    | cons v vs =>
      rw [List.forall₂_cons, ← i.publish?_self_iff, ← ih]
      cases h : i.publish? v <;> cases t : publishRecords? is vs <;> simp [publishRecords?, h, t]

/-- Fill the Global count and curve digest of each template using the checked image,
native retirement tapes and global rows. The incoming Global fields are ignored. -/
@[expose] def publishShardInteractions? (image : ProgramImage) (ss : List (Context × List ExecutionEvent)) (chunks : List Rows)
    (records : List (SP1PublicValues SP1Field)) : Option (List (SP1PublicValues SP1Field)) := do
  let interactions ← shardInteractions? image ss chunks
  publishRecords? interactions records

/-- Pair every record with one derived count and signed curve sum. -/
@[expose] def opensShardInteractions (image : ProgramImage) (ss : List (Context × List ExecutionEvent)) (chunks : List Rows)
    (records : List (SP1PublicValues SP1Field)) : Bool :=
  (shardInteractions? image ss chunks).any fun interactions =>
    decide (List.Forall₂ (fun i v => i.opens v = true) interactions records)

theorem opensShardInteractions_iff (image : ProgramImage) (ss : List (Context × List ExecutionEvent)) (chunks : List Rows)
    (records : List (SP1PublicValues SP1Field)) :
    opensShardInteractions image ss chunks records = true ↔ ∃ interactions,
      shardInteractions? image ss chunks = some interactions ∧
      List.Forall₂ Interactions.Realizes interactions records := by
  simp only [opensShardInteractions,Option.any_eq_true,decide_eq_true_eq,Interactions.opens_iff]

/-- The checker accepts precisely the record lists reproduced by the field constructor. -/
theorem publishShardInteractions?_self_iff (image : ProgramImage) (ss : List (Context × List ExecutionEvent)) (chunks : List Rows)
    (records : List (SP1PublicValues SP1Field)) :
    publishShardInteractions? image ss chunks records = some records ↔ opensShardInteractions image ss chunks records = true := by
  rw [opensShardInteractions_iff]
  cases h : shardInteractions? image ss chunks <;> simp [publishShardInteractions?,h,publishRecords?_self_iff]

private theorem publishRecords?_sound {interactions : List Interactions} {templates records : List (SP1PublicValues SP1Field)}
    (built : publishRecords? interactions templates = some records) :
    List.Forall₂ Interactions.Realizes interactions records ∧ List.Forall₂ (fun v w =>
      w = { v with global_count := w.global_count, global_cumulative_sum := w.global_cumulative_sum }) templates records := by
  induction interactions generalizing templates records with
  | nil => cases templates <;> simp_all [publishRecords?]
  | cons i rest ih =>
    cases templates with
    | nil => contradiction
    | cons v vs =>
      cases head : i.publish? v <;> cases tail : publishRecords? rest vs <;> simp [publishRecords?,head,tail] at built
      subst records
      obtain ⟨values,unchanged⟩ := ih tail
      exact ⟨.cons (i.publish?_sound head) values,.cons (i.publish?_fields head) unchanged⟩

/-- Each constructed contribution opens against the original physical rows, and the other
fields survive publication in their original record positions. -/
theorem publishShardInteractions?_sound {image : ProgramImage} {ss : List (Context × List ExecutionEvent)}
    {chunks : List Rows} {templates records : List (SP1PublicValues SP1Field)}
    (built : publishShardInteractions? image ss chunks templates = some records) :
    opensShardInteractions image ss chunks records = true ∧ List.Forall₂ (fun v w =>
      w = { v with global_count := w.global_count, global_cumulative_sum := w.global_cumulative_sum }) templates records := by
  cases h : shardInteractions? image ss chunks <;> simp [publishShardInteractions?,h] at built
  obtain ⟨realized,fields⟩ := publishRecords?_sound built
  exact ⟨(opensShardInteractions_iff ..).mpr ⟨_,h,realized⟩,fields⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
