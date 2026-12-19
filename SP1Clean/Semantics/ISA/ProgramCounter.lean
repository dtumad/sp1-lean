/-
Authors: Devon Tuma
-/
module

/-! # Program counters and jump links in the released ISA -/

@[expose] public section

namespace SP1Clean.Semantics

/-- The little-endian value of the three 16-bit PC limbs. -/
def pcBitsOfVals (a b c : Nat) : BitVec 64 := BitVec.ofNat 64 (a + b * 2 ^ 16 + c * 2 ^ 32)

/-- The pinned AIR represents an enabled `pc + 4` register write with three 16-bit limbs.
The decoded destination and the circuit gate supply the same write condition. -/
def JumpLinkFits (pc : Nat) (writesLink : Prop) : Prop := writesLink → pc + 4 < 2 ^ 48

end SP1Clean.Semantics
