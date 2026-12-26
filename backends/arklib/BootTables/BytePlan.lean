/-
Authors: Devon Tuma
-/
module

public import BootTables.Committed
public import CleanArkLib.LogUp.CombinedScan
public import ToClean.Air.ChannelSplit

/-! # Routing the installed SP1Byte ledger to an interactive check

The public registry selects a single byte channel. Its messages include the
signed multiplicities from the actual assignment. The same local checks and
all other balances remain mandatory. Failure to identify a unique channel or
to fit its full physical ledger into the cube yields no plan.
-/

@[expose] public section

open Clean

namespace SP1Clean.Export.BootTables.BytePlan
open Air.Flat Semantics Machine FormalModel BootExecution
open NativeShard.SpatialReads.Payload
attribute [local irreducible] assembly
open SP1Clean.Export.BootTables.Channels
open CleanArkLib.LogUp Committed
attribute [local instance 2000] FiniteField.instDecidableEq

variable {c : BootClaim} {l : Layout} {n : Nat}

/-- An auxiliary provider cannot satisfy the selector even with the same
display name. The arity is checked separately from the registry key. -/
def isByte : Index c l → Bool
  | .inl i => i.val.name == (SP1Clean.Channels.byteChannel (p := SP1Prime)).name
  | .inr _ => false

/-- Public parameters for a byte trial on a cube of dimension 'n'. -/
abbrev Plan (c : BootClaim) (l : Layout) (n : Nat) :=
  ChannelSource.Split.Bounded (isByte (c := c) (l := l)) (source c l).arity (source c l).capacity 4 (2 ^ n)

def install? (c : BootClaim) (l : Layout) (n : Nat) : Option (Plan c l n) :=
  let src := source c l
  ChannelSource.Split.bounded? (enumerate c l) isByte src.arity src.capacity 4 (2 ^ n)

namespace Plan

variable (p : Plan c l n)

/-- This is the width of the original physical byte ledger before padding. -/
def count := (source c l).capacity p.split.index

def degreeBound := p.split.degreeBound (source c l)

def rest := p.split.remaining (source c l)

def read := (source c l).read p.split.index

theorem degree_le (i : p.split.Other) : p.rest.capacity i - 1 ≤ p.degreeBound :=
  p.split.degree_le _ i

/-- The scan never reads the selected channel. The row checks still require
the original field assignment, including rows used by the byte ledger. -/
def scan {rounds : Nat} (w : EditWitness c l) (rs : Fin rounds → Fin (dimension c l) → SP1Field) : Bool :=
  p.rest.check p.split.enumerate Channels.check w rs

theorem scan_iff {rounds : Nat} (w : EditWitness c l) (rs : Fin rounds → Fin (dimension c l) → SP1Field) :
    p.scan w rs = true ↔ p.rest.Passes (fun v => Channels.check v = true) w rs :=
  ChannelSource.check_iff _ _ _ _ (fun _ => Iff.rfl) _ _

theorem valid_iff (w : EditWitness c l) :
    Combined.Valid p.rest (fun v => Channels.check v = true) p.read w ↔
      (source c l).Valid (fun v => Channels.check v = true) w :=
  (p.split.valid_iff (source c l) _ w).symm

/-- A replay tape is for tests. In the randomized theorem the verifier
draws its coins in order, after the corresponding prover messages. -/
abbrev Tape := Combined.Tape SP1Field ((source c l).arity p.split.index) n

def prove (w : EditWitness c l) (tape : p.Tape) : Combined.Proof SP1Field n :=
  Combined.prove p.room (p.read w) tape

variable {rounds trials : Nat}

/-- Replay a full disclosure and the check of every round polynomial and
final evaluation. There is no unverified evaluation oracle in this checker. -/
def verify (committed w : EditWitness c l) (rs : Fin rounds → Fin (dimension c l) → SP1Field)
    (tapes : Fin trials → p.Tape) (proofs : Fin trials → Combined.Proof SP1Field n) : Bool :=
  Combined.check (CleanArkLib.CommittedCheck.disclose _) () committed w () p.scan rs p.read p.room tapes proofs

theorem verify_honest {w : EditWitness c l} (good : (source c l).Valid (fun v => Channels.check v = true) w)
    (rs : Fin rounds → Fin (dimension c l) → SP1Field) (tapes : Fin trials → p.Tape) :
    p.verify w w rs tapes (fun i => p.prove w (tapes i)) = true := by
  apply Combined.check_honest _ _ _ _ _ p.scan rs p.read p.room tapes p.rest _ p.scan_iff
  · simp [CleanArkLib.CommittedCheck.disclose]
  · exact (p.valid_iff w).mpr good

end Plan

variable (layout : Packed.Policy) (c : BootClaim) (p : Plan c (layout c) n)

/-- Replacing this one check preserves the exact execution target. -/
theorem realizes (elf : ElfBootClaim) (loaded : elf.resolve? = some c) (w : Message layout c)
    (good : Combined.Valid p.rest (localOK layout c) p.read w) : target layout c elf w :=
  Committed.realizes layout c elf loaded w ((p.valid_iff w).mp good)

/-- This is an equivalence on the original assignment including invalid openings. -/
theorem valid_iff_system (w : Message layout c) :
    Combined.Valid p.rest (localOK layout c) p.read w ↔ Public.Satisfies layout c w :=
  (p.valid_iff w).trans (Channels.valid_iff layout c w)

end SP1Clean.Export.BootTables.BytePlan
