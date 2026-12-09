import SP1Clean.FormalModel.Contracts.StockGlobalInteraction
import SP1Clean.Semantics.Execution.LoadedWords

/-! # The released program's initial global digest

Program setup absorbs every loaded word and, for untrusted programs, each mapped page.
SP1 tries offsets in increasing order, lifts the first admissible hash to a receive point,
and subtracts it from the digest offset using the complete elliptic-curve group law.
-/

namespace SP1Clean.FormalModel.StockProgramSetup

open Septic StockGlobalSum StockGlobalInteraction

/-- Complete setup addition starts at the offset and subtracts every lifted contribution.
A failed lift or a final point at infinity has no affine key encoding. -/
def initial? (messages : List Message) : Option Coords :=
  (liftedSum? messages).bind fun total => affine? (offsetPoint - total)

/-- Parallel iteration of the two Rust hash maps can enumerate entries in any order. -/
theorem initial?_perm {xs ys : List Message} (h : xs.Perm ys) : initial? xs = initial? ys := by
  simp only [initial?,liftedSum?_perm h]

theorem initial?_eq_some_iff (messages : List Message) (d : Coords) :
    initial? messages = some d ↔ ∃ points, messages.mapM lift? = some points ∧
      Represents d (offsetPoint - points.sum) := by
  unfold initial? liftedSum?
  cases h : messages.mapM lift? <;> simp [affine?_eq_some_iff]

/-- The loader supplies a page map exactly when untrusted execution is enabled.
An enabled program can have an empty map. Keys use the released 36-bit page-index space. -/
abbrev ProtectionImage := Option (Std.TreeMap (BitVec 36) (BitVec 8))

/-- Hash inputs read by the released program setup, including occupied zero words. -/
def messages (image : Semantics.ProgramImage) (pages : ProtectionImage) : List Message :=
  let words := image.loadedWordMap.map fun (address,word) => memoryMessage address word
  words ++ (pages.toList.flatMap fun t => t.toList.map fun (page,mask) => pageMessage page.toNat mask)

/-- Open the program-dependent global fields of a machine key on the supplied loader data. -/
def opensSetup {D : Type} (image : Semantics.ProgramImage) (pages : ProtectionImage)
    (key : SP1MachineVerifyingKey F D) : Bool :=
  key.untrusted_config.enable_untrusted_programs == (if pages.isSome then 1 else 0) &&
    decide (initial? (messages image pages) = some (coords key.initial_global_cumulative_sum))

theorem opensSetup_iff {D : Type} (image : Semantics.ProgramImage) (pages : ProtectionImage)
    (key : SP1MachineVerifyingKey F D) :
    opensSetup image pages key = true ↔
      key.untrusted_config.enable_untrusted_programs = (if pages.isSome then 1 else 0) ∧
      ∃ points, (messages image pages).mapM lift? = some points ∧
        Represents (coords key.initial_global_cumulative_sum) (offsetPoint - points.sum) := by
  simp only [opensSetup,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,initial?_eq_some_iff]

end SP1Clean.FormalModel.StockProgramSetup
