module

public import SP1Clean.Proofs.Completeness.MixedCommitPublicValues
public import SP1Clean.Proofs.Completeness.MixedSyscallPublicValues
import SP1Clean.Semantics.Specs.U16toU8Bytes

/-! # Matching the historical PublicValues payload of an executed commitment -/

public section

open Clean

namespace SP1Clean.TraceGen.CommitBanks
open Circuit Air.Flat Channels Machine Semantics HostCommitChip

private theorem populated_octet (deferred : Bool) (c : CoreSyscallEvent) (previous : State SP1Field) (i : Fin 4) :
    ((populate deferred (message c) previous).digest (256 : SP1Field)⁻¹)[i.val] = ((c.arg2.toNat / 256 ^ i.val % 256 : ℕ) : SP1Field) := by
  let word := (message c).arg2
  let low := (U16toU8OperationSafe.populate word).low_bytes
  let octets := U16toU8OperationSafe.bytes (256 : SP1Field)⁻¹ word low
  let j : Fin 8 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  have unsigned : Word.isU64 word := by unfold word; rw [arg2_field]; exact Word.isU64_ofBitVec64 _
  have valid := U16toU8OperationSafe.spec_populate (unsigned 0) (unsigned 1) (unsigned 2) (unsigned 3) (1 : SP1Field) rfl
  obtain ⟨bounded,packed⟩ := valid.bytes
  have fits : octets[j.val].val < 256 := bounded j
  have bits : word.toBitVec64.extractLsb' (8*j.val) 8 = BitVec.ofNat 8 octets[j.val].val := by
    rw [packed,Word.bytesValue_extract]
    simp only [Fin.getElem_fin,Vector.getElem_map]
    rfl
  have value : word.toBitVec64 = c.arg2 := (congrArg Word.toBitVec64 (arg2_field c)).trans (Word.toBitVec64_ofBitVec64 _)
  rw [value] at bits
  have natural := congrArg BitVec.toNat bits
  change (c.arg2.extractLsb' (8 * i.val) 8).toNat = (octets[j.val].val % 2^8) at natural
  rw [BitVec.extractLsb'_toNat,Nat.mod_eq_of_lt fits,Nat.shiftRight_eq_div_pow,pow_mul] at natural
  have same : ((populate deferred (message c) previous).digest (256 : SP1Field)⁻¹)[i.val] = octets[j.val] := by fin_cases i <;> rfl
  exact same.trans ((ZMod.natCast_zmod_val _).symm.trans (congrArg Nat.cast natural.symm))

private theorem index_bits (f : AccessFrontier) (c : CoreSyscallEvent) (slot : Fin 8)
    (active : c.syscallId = SyscallInstrsChip.commitCode ∨ c.syscallId = SyscallInstrsChip.commitDeferredCode)
    (index : slot.val = c.arg1.toNat) :
    (syscallInstruction (p := SP1Prime) f c).digest_index_bits = Vector.ofFn (fun j : Fin 8 => if j = slot then 1 else 0) := by
  apply Vector.ext
  intro i hi
  simp only [syscallInstruction,Vector.getElem_ofFn,active,true_and,← index,Fin.ext_iff]

private theorem filter_zero (payload : PublicValueMsg SP1Field) (rest : List (Interaction SP1Field)) :
    (publicValuesChannel.pulledIfValue 0 payload :: rest).filter (fun i => decide (i.mult ≠ 0)) = rest.filter (fun i => decide (i.mult ≠ 0)) := by
  rw [List.filter_cons]
  rfl

private theorem filter_unit (payload : PublicValueMsg SP1Field) (rest : List (Interaction SP1Field)) :
    (publicValuesChannel.pulledIfValue 1 payload :: rest).filter (fun i => decide (i.mult ≠ 0)) =
      publicValuesChannel.pulledValue payload :: rest.filter (fun i => decide (i.mult ≠ 0)) := by
  rw [List.filter_cons]
  rfl

private theorem primary_reads (r : SyscallInstrsChip.Inputs SP1Field) (on : r.is_commit.result = 1) (off : r.is_commit_deferred.result = 0) :
    (MixedSyscallTable.publicPulls r).filter (fun i => decide (i.mult ≠ 0)) =
      (PublicValueMsg.scalar 145 1 :: List.ofFn (fun i : Fin 4 =>
        (⟨(32 + i.val : ℕ),4,r.digest_index_bits,r.digest_word[i.val]⟩ : PublicValueMsg SP1Field))).map publicValuesChannel.pulledValue := by
  simp only [MixedSyscallTable.publicPulls,on,off,mul_zero,filter_unit,filter_zero,List.filter_nil,List.map_cons,List.map_ofFn]
  rfl

private theorem deferred_reads (r : SyscallInstrsChip.Inputs SP1Field) (off : r.is_commit.result = 0)
    (on : r.is_commit_deferred.result = 1) (real : r.is_real = 1) :
    let v := r.op_c_memory.prev_value
    (MixedSyscallTable.publicPulls r).filter (fun i => decide (i.mult ≠ 0)) =
      [publicValuesChannel.pulledValue (PublicValueMsg.scalar 147 1),publicValuesChannel.pulledValue
        ⟨72,1,r.digest_index_bits,v[0] + (v[1] + (v[2] + v[3]*65536)*65536)*65536⟩] := by
  simp only [MixedSyscallTable.publicPulls,off,on,real,mul_one,filter_unit,filter_zero,List.filter_nil]

/-- The nonzero historical-value occurrences of an active primary or deferred ECALL
are the exact records published by the corresponding populated bank lane. -/
theorem syscall_public_payloads (f : AccessFrontier) (deferred : Bool) (c : CoreSyscallEvent) (slot : Fin 8)
    (previous : State SP1Field) (code : c.rawCode = (bankKind deferred).code) (index : slot.val = c.arg1.toNat)
    (bound : c.arg2.toNat < 2 ^ 32) :
    (MixedSyscallTable.publicPulls (syscallInstruction f c)).filter (fun i => decide (i.mult ≠ 0)) =
      (publicMessages deferred slot (populate deferred (message c) previous)).map publicValuesChannel.pulledValue := by
  let r := syscallInstruction (p := SP1Prime) f c
  obtain ⟨primary,secondary⟩ := syscallInstruction_commit_selectors f c
  have active : c.syscallId = SyscallInstrsChip.commitCode ∨ c.syscallId = SyscallInstrsChip.commitDeferredCode := by
    unfold CoreSyscallEvent.syscallId
    rw [code]
    cases deferred <;> decide
  have idx := index_bits f c slot active index
  have real : r.is_real = 1 := rfl
  have word : r.op_c_memory.prev_value = (message c).arg2 := rfl
  have upper : r.op_c_memory.prev_value[2] = 0 ∧ r.op_c_memory.prev_value[3] = 0 := by
    change (Word.ofNat (p := SP1Prime) c.arg2.toNat)[2] = _ ∧ (Word.ofNat (p := SP1Prime) c.arg2.toNat)[3] = _
    rw [Word.ofNat_limb2,Word.ofNat_limb3,Nat.div_eq_of_lt bound,Nat.div_eq_of_lt (by omega : c.arg2.toNat < 2^48)]
    simp
  change (MixedSyscallTable.publicPulls r).filter _ = _
  change r.is_commit.result = _ at primary
  change r.is_commit_deferred.result = _ at secondary
  change r.digest_index_bits = _ at idx
  cases deferred with
  | false =>
    have id : c.syscallId = SyscallInstrsChip.commitCode := by unfold CoreSyscallEvent.syscallId; rw [code]; decide
    have no : c.syscallId ≠ SyscallInstrsChip.commitDeferredCode := id ▸ (by decide : SyscallInstrsChip.commitCode ≠ _)
    have octet (i : Fin 4) : r.digest_word[i.val] = ((populate false (message c) previous).digest (256 : SP1Field)⁻¹)[i.val] := by
      rw [populated_octet]
      change ((if c.syscallId = SyscallInstrsChip.commitCode then Vector.ofFn _ else _ : Vector SP1Field 4)[i.val]) = _
      simp only [id,ite_true,Vector.getElem_ofFn]
    rw [primary_reads r (primary.trans (ite_eq_left id)) (secondary.trans (ite_eq_right no))]
    unfold publicMessages
    simp only [Bool.false_eq_true,ite_false]
    apply congrArg (List.map publicValuesChannel.pulledValue)
    apply congrArg (PublicValueMsg.scalar 145 1 :: ·)
    apply congrArg List.ofFn
    funext i
    simp only [idx,octet i,PublicValueMsg.atSlot]
  | true =>
    have id : c.syscallId = SyscallInstrsChip.commitDeferredCode := by unfold CoreSyscallEvent.syscallId; rw [code]; decide
    have no : c.syscallId ≠ SyscallInstrsChip.commitCode := id ▸ (by decide : SyscallInstrsChip.commitDeferredCode ≠ _)
    rw [deferred_reads r (primary.trans (ite_eq_right no)) (secondary.trans (ite_eq_left id)) real]
    change [publicValuesChannel.pulledValue (PublicValueMsg.scalar 147 1), publicValuesChannel.pulledValue ⟨72,1,r.digest_index_bits,
      r.op_c_memory.prev_value[0] + (r.op_c_memory.prev_value[1] +
        (r.op_c_memory.prev_value[2] + r.op_c_memory.prev_value[3] * 65536) * 65536) * 65536⟩] = _
    rw [upper.1,upper.2,zero_mul,zero_add,zero_mul,add_zero,idx,word]
    rfl

end SP1Clean.TraceGen.CommitBanks
