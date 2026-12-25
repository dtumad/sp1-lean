module

public import SP1Clean.Proofs.Chips.SyscallInstrsChip.PublicValues
public import SP1Clean.Proofs.Completeness.MixedSyscallTable
import SP1Clean.Soundness.HostCallProjection

/-! # The mixed ECALL table's ordered historical PublicValues reads

Every actual ECALL row and every padding row contributes seven physical occurrences.
The selector gates retain both commitment modes and the original release order.
-/

public section

open Clean

namespace SP1Clean.TraceGen.MixedSyscallTable
open Circuit Air.Flat Channels Soundness SyscallInstrsChip

/-- The complete seven pulls, expressed on the decoded physical ECALL input. -/
@[expose] def publicPulls (r : Inputs SP1Field) : List (Interaction SP1Field) :=
  let val := r.op_c_memory.prev_value
  let deferred := val[0] + (val[1] + (val[2] + val[3] * 65536) * 65536) * 65536
  [publicValuesChannel.pulledIfValue r.is_commit.result (PublicValueMsg.scalar 145 1),
   publicValuesChannel.pulledIfValue r.is_commit_deferred.result (PublicValueMsg.scalar 147 1),
   publicValuesChannel.pulledIfValue r.is_commit.result ⟨32,4,r.digest_index_bits,r.digest_word[0]⟩,
   publicValuesChannel.pulledIfValue r.is_commit.result ⟨33,4,r.digest_index_bits,r.digest_word[1]⟩,
   publicValuesChannel.pulledIfValue r.is_commit.result ⟨34,4,r.digest_index_bits,r.digest_word[2]⟩,
   publicValuesChannel.pulledIfValue r.is_commit.result ⟨35,4,r.digest_index_bits,r.digest_word[3]⟩,
   publicValuesChannel.pulledIfValue (r.is_real * r.is_commit_deferred.result) ⟨72,1,r.digest_index_bits,deferred⟩]

private theorem row_public (env : Environment SP1Field) :
    HostCallLedger.producer.operations.interactionValuesWith publicValuesChannel.toRaw env = publicPulls (HostCallLedger.input env) := by
  rw [Operations.interactionValuesWith,← HostCallProjection.other_interactions _ (by
    apply ne_of_apply_ne RawChannel.name
    decide),Component.interactionsWith_eq]
  change List.map (AbstractInteraction.eval env)
      (((main (varFromOffset Inputs 0 : Var Inputs SP1Field)).operations (size Inputs)).interactionsWith publicValuesChannel.toRaw) = _
  rw [Ledger.syscallInstrsInteractionsWith_public]
  simp only [Ledger.publicInteractions,List.map_cons,List.map_nil]
  repeat rw [Channel.eval_pulledIf (channel := publicValuesChannel)]
  rw [HostCallLedger.input,← eval_varFromOffset_valueFromOffset]
  simp only [publicPulls,PublicValueMsg.scalar,
    natConst,reduceWord,circuit_norm]

/-- All committed physical rows supply their exact ordered pull groups, including the
seven disabled occurrences of each generated padding row. -/
theorem public_ledger (compiled : List MixedCompiledRow) (data : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    (table compiled data hint fit).interactionsWith publicValuesChannel.toRaw = (inputs compiled).flatMap publicPulls := by
  let actual := table compiled data hint fit
  rw [← all_inputs compiled data actual.data hint fit,List.flatMap_map]
  change actual.table.flatMap _ = _
  apply List.flatMap_congr
  intro row _
  exact row_public (Environment.fromArray row actual.data)

/-- Released ECALL contributes seven PublicValues occurrences per physical table row. -/
theorem public_occurrences (compiled : List MixedCompiledRow) (data : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    ((table compiled data hint fit).interactionsWith publicValuesChannel.toRaw).length = 7 * (inputs compiled).length := by
  rw [public_ledger]
  induction inputs compiled with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rfl

end SP1Clean.TraceGen.MixedSyscallTable
