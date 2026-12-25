module

public import SP1Clean.Math.Address
public import Clean.Circuit.Channel
import Clean.Utils.Tactics.ProvableStructDeriving

/-! # Private read-only WRITE observation protocol

Three 16-bit limbs encode each canonical location and absolute time. The two inclusive
ranges describe the keys and incoming clocks where a supplied four-limb word is live.
The two structural channels acquire their meaning from physical ledger balance.
-/

public section

open Clean

namespace SP1Clean.WriteProbe

/-- A constant word on a closed range of keys and incoming clocks. -/
structure Version (F : Type) where
  /-- First admitted SP1 Memory bus address. -/
  firstKey : fields 3 F
  /-- Last admitted SP1 Memory bus address. -/
  lastKey : fields 3 F
  /-- First admitted incoming clock. -/
  lower : fields 3 F
  /-- Last admitted incoming clock. -/
  upper : fields 3 F
  /-- Held four-limb word. -/
  value : Word F
deriving ProvableStruct, DecidableEq
provable_struct_eval_lemmas Version

/-- A genuine Memory transition supplies its word at just that location. -/
@[expose] def Version.atKey {F : Type} (key lower upper : fields 3 F) (value : Word F) : Version F :=
  ⟨key,key,lower,upper,value⟩

/-- Both physical endpoints are exactly the named Memory key. -/
@[expose] def Version.IsPointAt {F : Type} (v : Version F) (key : fields 3 F) : Prop :=
  v.firstKey = key ∧ v.lastKey = key

/-- The host-facing receipt for one non-mutating probe. -/
structure Read (F : Type) where
  /-- x12 or an aligned guest RAM byte address. -/
  key : fields 3 F
  /-- Complete incoming CPU clock. -/
  clock : fields 3 F
  /-- Complete returned word. -/
  value : Word F
deriving ProvableStruct, DecidableEq
provable_struct_eval_lemmas Read

/-- Active observer columns. The key division witness is computed from the selected key. -/
structure Inputs (F : Type) where
  /-- Actual interval occurrence requested on the private version bus. -/
  version : Version F
  /-- Actual x12 or aligned RAM address requested by the host. -/
  key : fields 3 F
  /-- Incoming clock shared with the calling host row. -/
  clock : fields 3 F
  /-- Per-limb division witnesses for the aligned key check. -/
  quotients : fields 3 F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- The emitted receipt uses the requested key and the authenticated interval value. -/
@[expose] def Inputs.read {F : Type} (input : Inputs F) : Read F :=
  ⟨input.key, input.clock, input.version.value⟩

/-- A released WRITE probes x12 or an aligned RAM word in the guest window. -/
@[expose] def ValidKey (key : ℕ) : Prop :=
  key = 12 ∨ (2 ^ 16 ≤ key ∧ key < 2 ^ 48 ∧ key % 8 = 0)

/-- The row checks all packed values and compares the canonical clock in integer order. -/
@[expose] def Spec {p : ℕ} [Fact p.Prime] (input : Inputs (ZMod p)) : Prop :=
  Address.Bounded input.key ∧ ValidKey (Address.toNat input.key) ∧
  Word.isU64 input.version.value ∧ Address.Bounded input.version.lower ∧ Address.Bounded input.clock ∧
  Address.Bounded input.version.upper ∧ Address.toNat input.version.lower ≤ Address.toNat input.clock ∧
  Address.toNat input.clock ≤ Address.toNat input.version.upper ∧
  Address.Bounded input.version.firstKey ∧ Address.Bounded input.version.lastKey ∧
  Address.toNat input.version.firstKey ≤ Address.toNat input.key ∧ Address.toNat input.key ≤ Address.toNat input.version.lastKey

/-- A bounded read inside a one-key physical interval has exactly its original key limbs. -/
theorem Spec.point_key {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] {input : Inputs (ZMod p)}
    (spec : Spec input) {key : fields 3 (ZMod p)} (point : input.version.IsPointAt key) : input.key = key := by
  obtain ⟨valid,_,_,_,_,_,_,_,first,_,lo,hi⟩ := spec
  rw [point.1] at first lo
  rw [point.2] at hi
  exact (Address.ofNat_toNat valid).symm.trans ((congrArg Address.ofNat (Nat.le_antisymm hi lo)).trans (Address.ofNat_toNat first))

/-- Supplied by authenticated physical Memory versions and consumed by probe rows. -/
@[expose] def versionChannel {p : ℕ} : Channel (ZMod p) Version where
  name := "sp1.native.write_version"
  Guarantees _ _ := True

/-- Supplied by probe rows and consumed by the handler's x12 and packet-word requests. -/
@[expose] def readChannel {p : ℕ} : Channel (ZMod p) Read where
  name := "sp1.native.write_probe"
  Guarantees _ _ := True

end SP1Clean.WriteProbe
