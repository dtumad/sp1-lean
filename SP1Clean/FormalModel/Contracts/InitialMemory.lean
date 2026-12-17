module

public import SP1Clean.Semantics.Memory.Memory
public import SP1Clean.Math.Word

/-! # Initial-memory byte-read contract

A bounded address determines one byte in the supplied sparse memory. Interval endpoints and
comparison columns belong to the circuit implementation, below this input/output contract.
-/

public section

namespace SP1Clean.InitialMemoryLookup

open SP1Clean.Semantics

variable {p : ℕ} [Fact p.Prime]

/-- The returned byte is exactly the memory value at the bounded address. -/
@[expose] def Spec (memory : ByteMemory) (limit : ℕ) (address : Word (ZMod p)) (value : ZMod p) : Prop :=
  Word.isU64 address ∧ Word.toNat address < limit ∧
    value = (memory.read (Word.toNat address)).toNat

end SP1Clean.InitialMemoryLookup
