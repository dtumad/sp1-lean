module

public import SP1Clean.Semantics.Host.HintQueueRecords
public import SP1Clean.FormalModel.Contracts.HostCall
public import SP1Clean.FormalModel.Contracts.ClockOrder

/-! # Queue-head and node interfaces for native host calls

The state channel carries clock limbs, a queue pointer, and the allocation frontier. Node guarantees are local
representation bounds and descending links; actual byte identity and current-head truth must
be derived from the source/allocation and state ledgers. HINT_LEN preserves the head and allocation frontier while
advancing its private queue clock. Its two component variants hide empty/nonempty routing.
-/

public section

open Clean

namespace SP1Clean.HostHintQueue

open Circuit SP1Clean.Semantics.HintQueue

structure State (F : Type) where
  clk_high : F
  clk_low : F
  head : fields 3 F
  allocated : fields 3 F
deriving ProvableStruct
provable_struct_eval_lemmas State

/-- Allocation identities are fresh relative to the entire persistent store, including popped nodes. -/
@[expose] def State.Binds {p : ℕ} (state : State (ZMod p)) (store : Store)
    (hints : List SP1Clean.Semantics.Bytes) : Prop :=
  Address.Bounded state.head ∧ Address.Bounded state.allocated ∧
    Address.toNat state.allocated = store.size ∧ Represents store (Address.toNat state.head) hints

@[expose] def State.encode {p : ℕ} (clock head allocated : ℕ) : State (ZMod p) :=
  ⟨(clock / 2 ^ 24 : ℕ), (clock % 2 ^ 24 : ℕ), Address.ofNat head, Address.ofNat allocated⟩

@[expose] def stateChannel {p : ℕ} [Fact p.Prime] : Channel (ZMod p) State where
  name := "sp1.native.hint_queue_state"
  Guarantees _ _ := True

@[expose] def nodeChannel {p : ℕ} [Fact p.Prime] : Channel (ZMod p) NodeRecord where
  name := "sp1.native.hint_node"
  Guarantees record _ := record.Valid

end SP1Clean.HostHintQueue

namespace SP1Clean.HostHintLengthChip

open SP1Clean.Semantics

structure Inputs (F : Type) where
  call : HostCallChip.Message F
  previous : HostHintQueue.State F
  node : HintQueue.NodeRecord F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- Register encoding of the HINT_LEN syscall number. -/
@[expose] def codeWord {p : ℕ} : Word (ZMod p) := Word.ofBitVec64 SyscallKind.hintLength.code

/-- The all-ones return value for an empty hint queue. -/
@[expose] def emptyWord {p : ℕ} : Word (ZMod p) := Word.ofBitVec64 (BitVec.allOnes 64)

@[expose] def Inputs.clock {R : Type} (input : Inputs R) : ClockOrder.Inputs R :=
  ⟨input.previous.clk_high, input.previous.clk_low, input.call.clk_high, input.call.clk_low⟩

@[expose] def Inputs.next {R : Type} (input : Inputs R) : HostHintQueue.State R :=
  ⟨input.call.clk_high, input.call.clk_low, input.previous.head, input.previous.allocated⟩

@[expose] def HeadSpec {p : ℕ} [Fact p.Prime] (empty : Bool) (input : Inputs (ZMod p)) : Prop :=
  if empty then input.previous.head = 0 ∧ input.call.result = emptyWord
  else input.previous.head = input.node.pointer ∧ input.call.result = input.node.length ∧ input.node.Valid

@[expose] def Spec {p : ℕ} [Fact p.Prime] (empty : Bool) (input : Inputs (ZMod p)) : Prop :=
  input.call.code = codeWord ∧ ClockOrder.Spec input.clock ∧ HeadSpec empty input

end SP1Clean.HostHintLengthChip
