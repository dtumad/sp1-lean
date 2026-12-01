module

public import SP1Clean.Semantics.Execution.ControlSnapshot
public import SP1Clean.Semantics.Execution.ExecutionEncoding
public import SP1Clean.Semantics.Sail.SailMemoryExecute

/-! # Sparse ordinary loads and stores

The native memory domain checks the actual effective byte span and alignment. The finite actions
read or replace precisely the selected little-endian bytes, including a load to x0 and a store
which writes the same value. Width-specific reduction equations tie these actions to official Sail.
-/

@[expose] public section

namespace SP1Clean.Semantics.SailSnapshot
open Sail LeanRV64D LeanRV64D.Functions Advance Soundness.Target SailMem

private def spanOK (address width : Nat) : Bool :=
  decide (NativeLayout.guestMemory.ContainsSpan address width ∧ address % width = 0)

private def loadValue? (memory : ByteMemory) (address : Nat) (unsigned : Bool) : word_width → Option (BitVec 64)
  | 1 => some (extend_value unsigned (memory.read address))
  | 2 => some (extend_value unsigned (memory.read (address + 1) ++ memory.read address))
  | 4 => some (extend_value unsigned (memory.read (address + 3) ++ memory.read (address + 2) ++
      memory.read (address + 1) ++ memory.read address))
  | 8 => some (extend_value unsigned (memory.read (address + 7) ++ memory.read (address + 6) ++
      memory.read (address + 5) ++ memory.read (address + 4) ++ memory.read (address + 3) ++
      memory.read (address + 2) ++ memory.read (address + 1) ++ memory.read address))
  | _ => none

private def littleBytes (value count : Nat) : List (BitVec 8) :=
  (List.range count).map fun i => BitVec.ofNat 8 (value >>> (8 * i))

private def storeBytes? (value : BitVec 64) : word_width → Option (List (BitVec 8))
  | 1 => some [Sail.BitVec.extractLsb value 7 0]
  | 2 => some (littleBytes (Sail.BitVec.extractLsb value 15 0).toNat 2)
  | 4 => some (littleBytes (Sail.BitVec.extractLsb value 31 0).toNat 4)
  | 8 => some (littleBytes value.toNat 8)
  | _ => none

/-- Apply one supported memory execute stage to sparse state, using the released ordinary address domain. -/
@[no_expose] def memoryStage? (staged : SailSnapshot) : instruction → Option SailSnapshot
  | .LOAD (imm, .Regidx rs1, .Regidx rd, unsigned, width) => do
    let base ← staged.skeleton.get_reg? rs1
    let addr := (memoryEffectiveAddress base imm).toNat
    if spanOK addr width.toNat then do
      let value ← loadValue? staged.memory addr unsigned width
      pure (staged.writeGPR rd value)
    else none
  | .STORE (imm, .Regidx rs2, .Regidx rs1, width) => do
    let base ← staged.skeleton.get_reg? rs1
    let value ← staged.skeleton.get_reg? rs2
    let addr := (memoryEffectiveAddress base imm).toNat
    if spanOK addr width.toNat then do
      let bytes ← storeBytes? value width
      pure {staged with memory := staged.memory.writeBytes addr bytes}
    else none
  | _ => none

private theorem load_executes {s : SailSnapshot} {base : BitVec 64} (imm : BitVec 12) (b a : BitVec 5)
    (unsigned : Bool) (width : word_width) {value : BitVec 64} (cfg : SailConfigured s.realize)
    (read : s.skeleton.get_reg? b = some base)
    (inside : NativeLayout.guestMemory.ContainsSpan (memoryEffectiveAddress base imm).toNat width.toNat)
    (aligned : (memoryEffectiveAddress base imm).toNat % width.toNat = 0)
    (data : loadValue? s.memory (memoryEffectiveAddress base imm).toNat unsigned width = some value) :
    runSail (execute (.LOAD (imm, .Regidx b, .Regidx a, unsigned, width))) s.realize =
      .ok (.Retire_Success ()) (s.writeGPR a value).realize := by
  let addr := (memoryEffectiveAddress base imm).toNat
  have reading : s.realize.get_reg? b = some base := by rw [get_reg?_realize]; exact read
  have low : 2 ^ 16 ≤ addr := inside.1
  have high : addr + width.toNat ≤ 2 ^ 48 := inside.2
  have byte (n : Nat) (small : n < width.toNat) : s.realize.mem[addr + n]? = some (s.memory.read (addr + n)) := by
    change (s.memory.toSailMemory (2 ^ 48)).get? (addr + n) = _
    rw [ByteMemory.toSailMemory_get?, ite_eq_left (by omega)]
  rw [writeGPR_realize]
  unfold loadValue? at data
  split at data
  next =>
    cases Option.some.inj data
    exact execute_LOAD_reaches_width1 imm b a unsigned base _ s.realize cfg.init cfg.toValidMemConfig
          reading high low (by simpa only [addr, memoryEffectiveAddress, Nat.add_zero] using byte 0 (by decide))
  next =>
    cases Option.some.inj data
    exact execute_LOAD_reaches_width2 imm b a unsigned base _ _ s.realize cfg.init cfg.toValidMemConfig
          reading aligned high low (by simpa only [addr, memoryEffectiveAddress, Nat.add_zero] using byte 0 (by decide)) (byte 1 (by decide))
  next =>
    cases Option.some.inj data
    exact execute_LOAD_reaches_width4 imm b a unsigned base _ _ _ _ s.realize cfg.init cfg.toValidMemConfig
          reading aligned high low (by simpa only [addr, memoryEffectiveAddress, Nat.add_zero] using byte 0 (by decide))
          (byte 1 (by decide)) (byte 2 (by decide)) (byte 3 (by decide))
  next =>
    cases Option.some.inj data
    exact execute_LOAD_reaches_width8 imm b a unsigned base _ _ _ _ _ _ _ _ s.realize cfg.init cfg.toValidMemConfig
          reading aligned high low (by simpa only [addr, memoryEffectiveAddress, Nat.add_zero] using byte 0 (by decide))
          (byte 1 (by decide)) (byte 2 (by decide)) (byte 3 (by decide)) (byte 4 (by decide))
          (byte 5 (by decide)) (byte 6 (by decide)) (byte 7 (by decide))
  next => contradiction

private theorem store_executes {s : SailSnapshot} {base value : BitVec 64} (imm : BitVec 12) (b a : BitVec 5)
    (width : word_width) {bytes : List (BitVec 8)} (cfg : SailConfigured s.realize)
    (readB : s.skeleton.get_reg? b = some base) (readA : s.skeleton.get_reg? a = some value)
    (inside : NativeLayout.guestMemory.ContainsSpan (memoryEffectiveAddress base imm).toNat width.toNat)
    (aligned : (memoryEffectiveAddress base imm).toNat % width.toNat = 0)
    (data : storeBytes? value width = some bytes) :
    runSail (execute (.STORE (imm, .Regidx a, .Regidx b, width))) s.realize =
      .ok (.Retire_Success ()) ({s with memory := s.memory.writeBytes (memoryEffectiveAddress base imm).toNat bytes} : SailSnapshot).realize := by
  let addr := base + sign_extend (m := 64) imm
  have addrEq : memoryEffectiveAddress base imm = addr := by simp [memoryEffectiveAddress, addr, sign_extend]
  have readingB : s.realize.get_reg? b = some base := by rw [get_reg?_realize]; exact readB
  have readingA : s.realize.get_reg? a = some value := by rw [get_reg?_realize]; exact readA
  rw [addrEq] at inside aligned ⊢
  have low : 2 ^ 16 ≤ addr.toNat := inside.1
  have high : addr.toNat + width.toNat ≤ 2 ^ 48 := inside.2
  have align : is_aligned_vaddr (.Virtaddr addr) width.toNat = true := by rwa [is_aligned_vaddr_iff_mod]
  unfold storeBytes? at data
  split at data <;> try contradiction
  all_goals
    cases Option.some.inj data
    have range := range_subset_sp1_pma addr _ (by omega) low high
    first
      | rw [execute_STORE_reaches imm b a base value s.realize cfg.init cfg.toValidMemConfig readingB readingA align range]
      | rw [execute_STORE_reaches_width2 imm b a base value s.realize cfg.init cfg.toValidMemConfig readingB readingA align range]
      | rw [execute_STORE_reaches_width4 imm b a base value s.realize cfg.init cfg.toValidMemConfig readingB readingA align range]
      | rw [execute_STORE_reaches_width8 imm b a base value s.realize cfg.init cfg.toValidMemConfig readingB readingA align range]
    congr 1
    first
      | change (base + sign_extend (m := 64) imm).toNat + 1 ≤ 2 ^ 48 at high
      | change (base + sign_extend (m := 64) imm).toNat + 2 ≤ 2 ^ 48 at high
      | change (base + sign_extend (m := 64) imm).toNat + 4 ≤ 2 ^ 48 at high
      | change (base + sign_extend (m := 64) imm).toNat + 8 ≤ 2 ^ 48 at high
    simp (disch := omega) only [littleBytes, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append, Nat.reduceMul, Nat.shiftRight_zero, ByteMemory.writeBytes, Nat.add_assoc, Nat.reduceAdd,
      realize, skeleton, ByteMemory.toSailMemory_write, addr]

/-- The constructors handled by the sparse memory execute stage. -/
def MemoryInstruction : instruction → Prop
  | .LOAD _ | .STORE _ => True
  | _ => False

/-- Every finite memory result agrees with the official execute stage and its source satisfies
the native width-alignment and guest-address conditions. -/
theorem memoryStage?_sound {s post : SailSnapshot} {i : instruction} (cfg : SailConfigured s.realize)
    (ran : memoryStage? s i = some post) :
    MemoryInstruction i ∧ instructionMemoryEncoded s.skeleton.get_reg? i ∧
      runSail (execute i) s.realize = .ok (.Retire_Success ()) post.realize ∧ SailConfigured post.realize := by
  unfold memoryStage? at ran
  split at ran <;> try contradiction
  next imm b a unsigned width =>
    obtain ⟨base, rb, more⟩ := Option.bind_eq_some_iff.mp ran
    dsimp only at more
    split at more
    next span =>
      obtain ⟨inside, aligned⟩ := of_decide_eq_true span
      obtain ⟨value, data, same⟩ := Option.bind_eq_some_iff.mp more
      cases Option.some.inj same
      exact ⟨trivial, ⟨base, rb, inside, aligned⟩, load_executes imm b a unsigned width cfg rb inside aligned data,
        (writeGPR_realize s a value).symm ▸ SailConfigured.writeGPR cfg a value⟩
    next => contradiction
  next imm a b width =>
    obtain ⟨base, rb, more⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨value, ra, more⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at more
    split at more
    next span =>
      obtain ⟨inside, aligned⟩ := of_decide_eq_true span
      obtain ⟨bytes, data, same⟩ := Option.bind_eq_some_iff.mp more
      cases Option.some.inj same
      exact ⟨trivial, ⟨base, rb, inside, aligned⟩, store_executes imm b a width cfg rb ra inside aligned data,
        configured_with_memory cfg _⟩
    next => contradiction

private theorem load_value_exists (memory : ByteMemory) (address : Nat) (unsigned : Bool) (width : word_width)
    (ok : loadWidthOK width unsigned = true) : ∃ v, loadValue? memory address unsigned width = some v := by
  simp only [loadWidthOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  rcases ok with ((rfl | rfl) | rfl) | ⟨rfl, _⟩ <;> exact ⟨_, rfl⟩

private theorem store_bytes_exist (value : BitVec 64) (width : word_width) (ok : storeWidthOK width = true) :
    ∃ bytes, storeBytes? value width = some bytes := by
  simp only [storeWidthOK, Bool.or_eq_true, beq_iff_eq] at ok
  rcases ok with ((rfl | rfl) | rfl) | rfl <;> exact ⟨_, rfl⟩

/-- The existing semantic encoding conditions suffice to construct the finite execute result. -/
theorem memoryStage?_complete (s : SailSnapshot) {i : instruction} (cfg : SailConfigured s.realize)
    (mem : MemoryInstruction i) (supported : instructionImageOK i = true)
    (encoded : instructionMemoryEncoded s.skeleton.get_reg? i) : ∃ post, memoryStage? s i = some post := by
  unfold MemoryInstruction at mem
  split at mem
  next args =>
    rcases args with ⟨imm, ⟨b⟩, ⟨a⟩, unsigned, width⟩
    obtain ⟨base, rb, inside, aligned⟩ := encoded
    change s.skeleton.get_reg? b = some base at rb
    have span : spanOK (memoryEffectiveAddress base imm).toNat width.toNat = true := decide_eq_true ⟨inside, aligned⟩
    obtain ⟨v, data⟩ := load_value_exists s.memory (memoryEffectiveAddress base imm).toNat unsigned width supported
    exact ⟨s.writeGPR a v, by simp [memoryStage?, rb, span, data]⟩
  next args =>
    rcases args with ⟨imm, ⟨a⟩, ⟨b⟩, width⟩
    obtain ⟨base, rb, inside, aligned⟩ := encoded
    change s.skeleton.get_reg? b = some base at rb
    have span : spanOK (memoryEffectiveAddress base imm).toNat width.toNat = true := decide_eq_true ⟨inside, aligned⟩
    obtain ⟨value, ra⟩ := initialized_gpr s.skeleton (configured_with_memory cfg ∅).init a
    obtain ⟨bytes, data⟩ := store_bytes_exist value width supported
    exact ⟨{s with memory := s.memory.writeBytes (memoryEffectiveAddress base imm).toNat bytes},
      by simp [memoryStage?, rb, ra, span, data]⟩
  next => contradiction

/-- Execute and retire one load or store entirely on sparse input. -/
def memoryRetire? (source : SailSnapshot) (pc : BitVec 64) (i : instruction) : Option SailSnapshot := do
  let post ← memoryStage? (stageRetirement source pc) i
  finishRetirement? post

private theorem staged_gpr (s : SailSnapshot) {pc : BitVec 64} (atPc : s.registers.get? Register.PC = some pc) :
    (stageRetirement s pc).skeleton.get_reg? = s.realize.get_reg? := by
  rw [← get_reg?_realize, get_reg?_realize s]
  exact funext (stageRetirement_inputs s atPc).2.2

/-- Successful sparse RAM retirement authenticates its complete written state, actual access
window and alignment through the original execution relation. -/
theorem memoryRetire?_sound {s final : SailSnapshot} {program : GuestProgram} {pc : BitVec 64} {word : BitVec 32}
    {i : instruction} (cfg : SailConfigured s.realize) (loaded : RomLoaded program s.realize)
    (atPc : s.registers.get? Register.PC = some pc) (fetched : program.fetchWord pc = some word)
    (decoded : ConfiguredDecode word i) (ran : memoryRetire? s pc i = some final) :
    instructionMemoryEncoded s.realize.get_reg? i ∧ SailRetiresNormally s.realize final.realize := by
  obtain ⟨post, stage, done⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, encoded, actual, configured⟩ := memoryStage?_sound (stageRetirement_configured s pc cfg) stage
  rw [staged_gpr s atPc] at encoded
  obtain ⟨out, same, normal⟩ := normal_of_execute cfg loaded atPc fetched decoded actual configured
  exact ⟨encoded, Option.some.inj (same.symm.trans done) ▸ normal⟩

/-- A supported encoded memory occurrence constructs its complete normally retired outgoing snapshot. -/
theorem memoryRetire?_normal (s : SailSnapshot) {program : GuestProgram} {pc : BitVec 64} {word : BitVec 32}
    {i : instruction} (cfg : SailConfigured s.realize) (loaded : RomLoaded program s.realize)
    (atPc : s.registers.get? Register.PC = some pc) (fetched : program.fetchWord pc = some word)
    (decoded : ConfiguredDecode word i) (mem : MemoryInstruction i) (supported : instructionImageOK i = true)
    (encoded : instructionMemoryEncoded s.realize.get_reg? i) :
    ∃ final, memoryRetire? s pc i = some final ∧ SailRetiresNormally s.realize final.realize := by
  rw [← staged_gpr s atPc] at encoded
  have prepared := stageRetirement_configured s pc cfg
  obtain ⟨post, stage⟩ := memoryStage?_complete _ prepared mem supported encoded
  obtain ⟨_, _, actual, configured⟩ := memoryStage?_sound prepared stage
  obtain ⟨final, done, normal⟩ := normal_of_execute cfg loaded atPc fetched decoded actual configured
  exact ⟨final, by simp [memoryRetire?, stage, done], normal⟩

end SP1Clean.Semantics.SailSnapshot
