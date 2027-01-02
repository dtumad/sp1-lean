module

import SP1Clean.Semantics.ISA.InstructionDecode
import SP1Clean.Semantics.Sail.SailDecode

/-! # Symbolic reduction of the pinned Sail instruction decoder

The generated decoder has a large ordered cascade. These tactics reduce only its current guard
or monadic scrutinee, keeping untaken continuations opaque. Bit-field guards use kernel-checked
arithmetic and propositional reasoning; configured CSR reads use the existing Sail lemmas.
No tactic executes the generated model through the native compiler.
-/

public section

namespace SP1Clean.SailDecode.Symbolic

open LeanRV64D LeanRV64D.Functions Sail
open SP1Clean SP1Clean.Semantics SP1Clean.SailDecode
open SP1Clean.Semantics.InstructionDecode

private theorem run_guard_true {α : Type} (b : Bool) (yes no : SailM α) (s : SailState)
    (hb : b = true) : runSail (if b then yes else no) s = runSail yes s := by rw [hb]; rfl

private theorem run_guard_false {α : Type} (b : Bool) (yes no : SailM α) (s : SailState)
    (hb : b = false) : runSail (if b then yes else no) s = runSail no s := by rw [hb]; rfl

private theorem ntl_matches (v : BitVec 5) : encdec_ntl_backwards_matches v =
    (v.toNat == 2 || v.toNat == 3 || v.toNat == 4 || v.toNat == 5) := by
  unfold encdec_ntl_backwards_matches
  split <;> simp_all [BitVec.toNat_eq]

private theorem cbop_matches (v : BitVec 5) : encdec_cbop_zicbop_backwards_matches v =
    (v.toNat == 0 || v.toNat == 1 || v.toNat == 3) := by
  unfold encdec_cbop_zicbop_backwards_matches
  split <;> simp_all [BitVec.toNat_eq]

private theorem bool_matches (v : BitVec 1) : bool_bit_backwards_matches v = true := by
  have hv := v.isLt
  unfold bool_bit_backwards_matches
  split <;> simp_all [BitVec.toNat_eq]
  omega

private theorem width_matches (v : BitVec 2) : width_enc_backwards_matches v = true := by
  have hv := v.isLt
  unfold width_enc_backwards_matches
  split <;> simp_all [BitVec.toNat_eq]
  omega

private theorem ceCfi (s : SailState) (cfg : SailConfigured s) :
    runSail (currentlyEnabled extension.Ext_Zicfilp) s = .ok false s := by
  have h := ceZicfilp_bind_apply s cfg.init cfg.priv cfg.mseccfg_disabled
    (fun b => pure b)
  have h' : runSail (currentlyEnabled extension.Ext_Zicfilp) s = runSail (pure false : SailM Bool) s := by
    simpa only [bind_pure] using h
  exact h'.trans rfl

/-- The decoder's short-circuit M-or-Zmmul check succeeds from the configured M bit. -/
private theorem ceMul (s : SailState) (cfg : SailConfigured s) :
    runSail (currentlyEnabled extension.Ext_M <||> currentlyEnabled extension.Ext_Zmmul) s = .ok true s := by
  simp only [orM, toBool, runSail_bind, ceM_apply s cfg.init cfg.misa_m, runSail_pure]

/-- In a successful arm, the result of decoding determines the optional
instruction passed to the continuation. Read it from the goal once. -/
private theorem run_instruction_arm
    (m : SailM (Option instruction)) (k : Option instruction → SailM instruction)
    (s : SailState) {i : instruction} (picked : runSail m s = .ok (some i) s)
    (done : runSail (k (some i)) s = .ok i s) : runSail (m >>= k) s = .ok i s :=
  (run_bind_step m (some i) k s picked).trans done

/-- Excluding reserved hint words rules out the Zicbop and NTL guards at the
head of Sail's decoder, independently of the enabled extensions. -/
private theorem hint_guards {word : BitVec 32} (h : reservedHint word = false) :
    ((encdec_cbop_zicbop_backwards_matches (Sail.BitVec.extractLsb word 24 20) &&
      encdec_reg_backwards_matches (Sail.BitVec.extractLsb word 19 15)) &&
      (Sail.BitVec.extractLsb word 14 0 == 0x6013#15)) = false ∧
    (encdec_ntl_backwards_matches (Sail.BitVec.extractLsb word 24 20) &&
      ((Sail.BitVec.extractLsb word 31 25 == 0#7) &&
        (Sail.BitVec.extractLsb word 19 0 == 0x00033#20))) = false := by
  simp [reservedHint, cbop_matches, ntl_matches, SP1Clean.Semantics.InstructionDecode.bits,
    Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', Bool.or_eq_false_iff] at h ⊢
  tauto

/-- Read the same field by the inclusive Sail endpoints or the parser's start and width. -/
private theorem sailField (word : BitVec 32) (hi lo : ℕ) :
    Sail.BitVec.extractLsb word hi lo = bits word lo (hi - lo + 1) := rfl

/-- Rewrite known whole bit fields before converting remaining guards to natural arithmetic.
That order keeps the generated encoding maps reducible at symbolic operand values. -/
macro "sail_decode_guard" : tactic => `(tactic| (
  -- A different opcode discards the whole arm, even when its other guards are symbolic.
  try simp only [sailField, Nat.reduceSub, Nat.reduceAdd, *, BitVec.reduceBEq, Bool.and_false,
    Bool.false_and, Bool.and_true, Bool.true_and]
  all_goals simp_all [bool_matches, width_matches, LeanRV64D.Functions.base_E_enabled,
    LeanRV64D.not, encdec_reg_backwards_matches, encdec_uop_backwards_matches,
    encdec_iop_backwards_matches, encdec_bop_backwards_matches, Bool.and_eq_true,
    Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
    beq_iff_eq, bne_iff_ne, BitVec.toNat_eq, SP1Clean.Semantics.InstructionDecode.bits,
    Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceSub,
    Nat.reduceAdd, Nat.div_one, Nat.mod_self, Nat.reduceMod]
  all_goals first | omega | tauto))

/-- Reduce one decoder guard or state-preserving monadic scrutinee at a time. The continuation
stays opaque until that step has a proof; no rewrite searches the untaken decoder suffix. -/
syntax "sail_decode_step " term ", " term : tactic
macro_rules
| `(tactic| sail_decode_step $s, $cfg) => `(tactic| (
  conv_lhs => arg 1; whnf
  all_goals first
  | rfl
  | (refine (run_guard_false _ _ _ $s ?_).trans ?_
     · sail_decode_guard)
  | (refine (run_guard_true _ _ _ $s ?_).trans ?_
     · sail_decode_guard)
  | (refine (run_bind_step _ true _ $s (by rw [cePause_apply]; rfl)).trans ?_)
  | (refine (run_bind_step _ false _ $s (ceCfi $s $cfg)).trans ?_)
  | (refine (run_bind_step _ true _ $s (ceMul $s $cfg)).trans ?_)
  | (refine (run_bind_step _ true _ $s (ceM_apply $s ($cfg).init ($cfg).misa_m)).trans ?_)
  | (refine (run_bind_step _ true _ $s (ceZmmul_apply $s ($cfg).init ($cfg).misa_m)).trans ?_)
  | (refine (run_bind_step _ none _ $s ?_).trans ?_
     · sail_decode_step $s, $cfg)
  | (refine run_instruction_arm _ _ $s ?_ ?_
     · sail_decode_step $s, $cfg)
  | (refine (run_bind_step _ ?value _ $s ?_).trans ?_
     rotate_left
     · simp_all only [SP1Clean.Semantics.InstructionDecode.bits, Sail.BitVec.extractLsb,
         BitVec.extractLsb, BitVec.extractLsb']
       all_goals simp_all [LeanRV64D.Functions.base_E_enabled, LeanRV64D.not,
         encdec_uop_backwards_matches, encdec_reg_backwards_matches, encdec_uop_backwards,
         encdec_reg_backwards, encdec_iop_backwards,
         encdec_bop_backwards, Sail.BitVec.extractLsb, BitVec.extractLsb,
         LeanRV64D.Functions.regidx_bit_width, SP1Clean.Semantics.InstructionDecode.bits,
         BitVec.extractLsb', BitVec.toNat_eq, runSail_pure]
       all_goals rfl)
  | (refine congrArg (fun value => EStateM.Result.ok value $s) ?_
     simp_all only [SP1Clean.Semantics.InstructionDecode.bits, Sail.BitVec.extractLsb,
       BitVec.extractLsb, BitVec.extractLsb']
     all_goals simp_all [width_enc_backwards, bool_bit_backwards, Sail.BitVec.extractLsb,
       BitVec.extractLsb, LeanRV64D.Functions.regidx_bit_width,
       SP1Clean.Semantics.InstructionDecode.bits, BitVec.extractLsb']
     all_goals and_intros
     all_goals first | rfl | apply BitVec.eq_of_toNat_eq
     all_goals simp only [BitVec.toNat, BitVec.ofNat, Fin.Internal.ofNat_eq_ofNat,
       Fin.ofNat, Nat.mod_mod])
  all_goals sail_decode_step $s, $cfg
))

/-- Discharge both reserved hint guards before walking the instruction families.
The remaining guards use only the opcode, subfields and configured state. -/
macro "sail_decode_walk " s:term ", " cfg:term ", " hints:term : tactic => `(tactic| (
  conv_lhs => arg 1; whnf
  refine (run_guard_false _ _ _ $s (hint_guards $hints).1).trans ?_
  conv_lhs => arg 1; whnf
  refine (run_guard_false _ _ _ $s (hint_guards $hints).2).trans ?_
  sail_decode_step $s, $cfg))

end SP1Clean.SailDecode.Symbolic
