module

public import SP1Clean.Proofs.Chips.SyscallInstrsChip.Ledger

/-! # All seven PublicValues sites of the released ECALL circuit -/

public section

open Clean

namespace SP1Clean.SyscallInstrsChip.Ledger
open Circuit Channels

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- Historical commit flags, primary digest octets and deferred field value, including
the disabled side of the bank selection at every row. -/
@[expose] def publicInteractions (r : Var Inputs (ZMod p)) : List (AbstractInteraction (ZMod p)) :=
  [(publicValuesChannel.pulledIf r.is_commit.result (PublicValueMsg.scalar (natConst 145) 1)).toRaw,
   (publicValuesChannel.pulledIf r.is_commit_deferred.result (PublicValueMsg.scalar (natConst 147) 1)).toRaw,
   (publicValuesChannel.pulledIf r.is_commit.result ⟨natConst 32,natConst 4,r.digest_index_bits,r.digest_word[0]⟩).toRaw,
   (publicValuesChannel.pulledIf r.is_commit.result ⟨natConst 33,natConst 4,r.digest_index_bits,r.digest_word[1]⟩).toRaw,
   (publicValuesChannel.pulledIf r.is_commit.result ⟨natConst 34,natConst 4,r.digest_index_bits,r.digest_word[2]⟩).toRaw,
   (publicValuesChannel.pulledIf r.is_commit.result ⟨natConst 35,natConst 4,r.digest_index_bits,r.digest_word[3]⟩).toRaw,
   (publicValuesChannel.pulledIf (r.is_real * r.is_commit_deferred.result)
      ⟨natConst 72,natConst 1,r.digest_index_bits,reduceWord r.op_c_memory.prev_value⟩).toRaw]

/-- The full ordered projection includes seven pulls regardless of the selected syscall. -/
theorem syscallInstrsInteractionsWith_public (r : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main r).operations offset).interactionsWith publicValuesChannel.toRaw = publicInteractions r := by
  simp only [Operations.interactionsWith,syscallInstrsInteractionBlocks,isZeroInteractions,pcArmInteractions,
    writeArmInteractions,dispatchArmInteractions,commitArmInteractions,u16toU8SafeInteractions,u16CompareInteractions,
    fieldBoundArmInteractions,cpuStateInteractions,registerAccessColsInteractions,registerAccessTimestampInteractions,
    ChannelInteraction.toRaw_channel,List.filter_cons,List.filter_nil,List.append_nil,List.nil_append,List.cons_append,
    decide_eq_true_eq,ite_true,ite_false,byteChannel_eq_publicValuesChannel_false,stateChannel_eq_publicValuesChannel_false,
    memoryChannel_eq_publicValuesChannel_false,programChannel_eq_publicValuesChannel_false,exitChannel_eq_publicValuesChannel_false,
    syscallChannel_eq_publicValuesChannel_false]
  rfl

end SP1Clean.SyscallInstrsChip.Ledger
