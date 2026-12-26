/-
Authors: Devon Tuma
-/
module

public import BootTables.Public
public import ToClean.Gadgets.ByteChunkReads

/-! # Recovering the private suffix with a fixed field reader

Only the public capacity selects the program. Each operation names one column and one
position in the source queue and returns one field element. For capacity `q` the
reader makes `3 * q - 1` requests on every path, using natural subtraction. This is
the least uniform budget for reproducing the projection on all raw queues, including
malformed ones. It recovers the same private tape as the ArkLib projection.

The count assumes an available assignment. It excludes authentication, answering a
request, decoding the local copies and other computation between requests. The lower
bounds concern recovery of the particular tape. A program allowed to return any witness
for the language might have no reason to distinguish different tapes.
-/

@[expose] public section

namespace SP1Clean.Export.BootTables.FieldReads

open PFunctor FreeM
open Semantics FormalModel BootExecution Gadgets.ByteChunks Gadgets.ByteChunks.Reader

/-! ## A measured reader at the public ELF layout -/

/-- An invalid file admits no assignment. Its reader can have zero capacity. -/
def capacity (layout : Packed.Policy) : Option BootClaim → Nat
  | none => 0
  | some c => (layout c).advice.queue

/-- Only the handler sees the packed assignment. It answers requests from this source. -/
def source (layout : Packed.Policy) : (b : Option BootClaim) → Packed.Assignment layout b →
    Input (capacity layout b) SP1Field
  | none, v => PEmpty.elim v
  | some _, v => v.advice.source

/-- Read the private suffix with the fixed program for this capacity. -/
def readSuffix (layout : Packed.Policy) (b : Option BootClaim) (v : Packed.Assignment layout b) :
    List Bytes :=
  run (cell (source layout b v)) (decode (capacity layout b))

/-- The field reader agrees with the ArkLib projection even if the assignment is rejected. -/
theorem readSuffix_eq (layout : Packed.Policy) (elf : ElfBootClaim)
    (v : Packed.Assignment layout elf.resolve?) :
    readSuffix layout elf.resolve? v = (Public.extract layout).wit elf () () v := by
  change _ = BootTables.suffix elf.resolve? (Packed.project layout elf.resolve? v)
  generalize elf.resolve? = b at *
  cases b with
  | none => cases v
  | some c => exact decode_eq (v : EditWitness c (layout c)).advice.source

/-- Fix the capacity from the ELF and supply the source queue to the same handler. -/
def measured (layout : Packed.Policy) (b : Option BootClaim) :
    MeasuredProgram (Packed.Assignment layout b) (List Bytes) (Unit → Nat) :=
  (Reader.measured SP1Prime (capacity layout b)).contramap (source layout b)

theorem measured_realizes (layout : Packed.Policy) (elf : ElfBootClaim) :
    (measured layout elf.resolve?).Realizes ((Public.extract layout).wit elf () ()) :=
  fun v => (readSuffix_eq layout elf v).symm

theorem measured_cost (layout : Packed.Policy) (b : Option BootClaim) :
    (measured layout b).CostAtMost (fun _ => 3 * capacity layout b - 1) :=
  (Reader.measured_cost (p := SP1Prime) _).contramap (source layout b)

theorem readSuffix_sound (layout : Packed.Policy) (elf : ElfBootClaim)
    (v : Packed.Assignment layout elf.resolve?) (ok : (Public.system layout).satisfies elf () () v) :
    elf.Executes (readSuffix layout elf.resolve? v) := by
  rw [readSuffix_eq]
  exact (Public.extract layout).preserves elf () () v ok

theorem release_iff (elf : ElfBootClaim) (preset : elf.limits.LE InstalledAssembly.fixedProviderPreset)
    (hs : List Bytes) :
    elf.Executes hs ↔ ∃ v, readSuffix releaseLayout elf.resolve? v = hs ∧
      (Public.system releaseLayout).satisfies elf () () v := by
  simp only [readSuffix_eq]
  exact Public.elf_executes_iff elf preset hs

/-! ## Reader lower bounds at the SP1 field size -/

/-- A KoalaBear field answer carries at most 31 bits. -/
theorem lower_bound (m b : Nat) {n : Nat} (t : Program SP1Prime n)
    (h : t.IsChargeBound (fun _ => 1) b)
    (correct : ∀ xs : Bytes, xs.length = m → run (cell (pack n [xs])) t = [xs]) :
    8 * m ≤ 31 * b :=
  Reader.lower_bound (by decide : SP1Prime ≤ 2 ^ 31) m b t h correct

/-- The minimum worst-case budget for a reader required to handle every raw queue.
A reader restricted to accepting assignments has a different specification. -/
theorem projection_budget_iff (n b : Nat) :
    (∃ t : Program SP1Prime n, (∀ x, run (cell x) t = opened x) ∧ t.IsChargeBound (fun _ => 1) b) ↔
      3 * n - 1 ≤ b :=
  Reader.projection_budget_iff (by decide : 2 ^ 8 < SP1Prime) n b

/-- Even a single slot distinguishes an empty queue from one empty chunk. -/
theorem needs_read {n : Nat} (room : 1 ≤ n) (t : Program SP1Prime n)
    (ht : ∀ x, run (cell x) t = opened x) : ¬ t.IsChargeBound (fun _ => 1) 0 := by
  intro hz
  have hb := (projection_budget_iff n 0).mp ⟨t, ht, hz⟩
  omega

/-- For a fixed ELF, any reader recovering the projected tape on satisfying assignments
must distinguish every family of different executing tapes. Even arbitrary access to one
field per response obeys this bound. Only accepting paths need a read budget. -/
theorem accepted_family {I X : Type} [Fintype X] (elf : ElfBootClaim)
    (preset : elf.limits.LE InstalledAssembly.fixedProviderPreset)
    (xs : X → List Bytes) (distinct : Function.Injective xs)
    (valid : ∀ i, elf.Executes (xs i))
    (get : Packed.Assignment releaseLayout elf.resolve? → I → SP1Field)
    (t : FreeM (monomial I SP1Field) (List Bytes)) (b : Nat)
    (budget : ∀ v, (Public.system releaseLayout).satisfies elf () () v → reads (get v) t ≤ b)
    (correct : ∀ v, (Public.system releaseLayout).satisfies elf () () v →
      run (get v) t = (Public.extract releaseLayout).wit elf () () v) :
    Fintype.card X ≤ SP1Prime ^ b := by
  choose w same sat using fun i => (Public.elf_executes_iff elf preset (xs i)).mp (valid i)
  have eq (i : X) : run (get (w i)) t = xs i := (correct (w i) (sat i)).trans (same i)
  have sep : Function.Injective (fun i => run (get (w i)) t) := by
    intro i j h
    exact distinct ((eq i).symm.trans (h.trans (eq j)))
  have bound := size_bound (fun i => get (w i)) t b (fun i => budget _ (sat i)) sep
  simpa only [SP1Field, ZMod.card] using bound

end SP1Clean.Export.BootTables.FieldReads
