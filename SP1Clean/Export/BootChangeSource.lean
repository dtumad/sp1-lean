module

public import SP1Clean.Export.BootChangePorts
public import SP1Clean.Semantics.Memory.WordIntervalTable
import ToClean.Air.ReaderCounts

/-! # Source words for the minimal boot change inventory

A public bank contains one singleton interval per register and one interval per
maximal constant run of aligned RAM words. Every private query consumes one
tagged interval. The read counts are advice, checked by exact channel balance.
An omitted zero-filled RAM region would make the completeness direction fail.
-/

public section

open Clean

namespace SP1Clean.Export.BootChangeSource
open Air.Flat Circuit Semantics FinalMemoryChange

/-- A register/RAM tag and a half-open range of byte addresses with a common word. -/
abbrev Origin := ProvablePair field WordIntervalRow

private def register (s : MemorySnapshot) (i : Fin 32) : Origin SP1Field :=
  (0, ⟨Word.ofBitVec64 (BitVec.ofNat 64 i.val), Word.ofBitVec64 (BitVec.ofNat 64 (i.val + 1)),
    Word.ofBitVec64 s.registers[i]⟩)

/-- The entire 48-bit address window, including addresses below the register cutoff. -/
def bank (s : MemorySnapshot) : List (Origin SP1Field) :=
  List.ofFn (register s) ++ (s.memory.wordPartition (2^45)).rows.map (fun r => (1, r.encodeWords))

/-- Each original live RAM word can introduce at most two run boundaries. -/
theorem length_le (s : MemorySnapshot) :
    (bank s).length ≤ 33 + 2 * (s.memory.wordSupport (2^45)).card := by
  simp only [bank, List.length_append, List.length_ofFn, List.length_map]
  have := s.memory.wordPartition_length_le (2^45)
  omega

/-- Every register bank has a zeroth row, available as a fallback for malformed edits. -/
theorem bank_pos (s : MemorySnapshot) : 0 < (bank s).length := by
  simp [bank]

/-- Public interval traffic. -/
def source : Channel SP1Field Origin where
  name := "sp1.boot.change_source"
  Guarantees _ _ := True

/-- Lend arbitrary field weights to the public intervals and pull every query once. -/
def ports (s : MemorySnapshot) {n : Nat} (weights : Var (fields (bank s).length) SP1Field)
    (queries : Var (ProvableVector Origin n) SP1Field) : List (AbstractInteraction SP1Field) :=
  (List.ofFn fun i : Fin (bank s).length =>
    (source.emitted weights[i] (const (M := Origin) (bank s)[i])).toRaw) ++
  queries.toList.map (fun q => (source.pulled q).toRaw)

/-- Signed ledger of the public bank and a private query per word slot. -/
@[expose] def ledger (s : MemorySnapshot) {n : Nat} (weights : fields (bank s).length SP1Field)
    (queries : ProvableVector Origin n SP1Field) : List (Interaction SP1Field) :=
  (List.ofFn fun i : Fin (bank s).length => source.pushedIfValue weights[i] (bank s)[i]) ++
    queries.toList.map source.pulledValue

theorem eval_ports (s : MemorySnapshot) {n : Nat} (weights : Var (fields (bank s).length) SP1Field)
    (queries : Var (ProvableVector Origin n) SP1Field) (env : Environment SP1Field) :
    (ports s weights queries).map (AbstractInteraction.eval env) =
      ledger s (eval env weights) (eval env queries) := by
  rw [ports, ledger, List.map_append, List.map_ofFn, eval_vector (α := Origin), Vector.toList_map,
    List.map_map, List.map_map]
  apply congrArg₂ (· ++ ·)
  · apply congrArg List.ofFn
    funext i
    rw [Function.comp_apply, Channel.eval_emitted (channel := source) (mult := weights[i])
      (msg := const (M := Origin) (bank s)[i]) (env := env), ProvableType.Clean.eval_const]
    exact congrArg (fun w => source.pushedIfValue w (bank s)[i])
      (ProvableType.Clean.getElem_eval_fields env weights i.val i.isLt)
  · apply List.map_congr_left
    intro q _
    exact Channel.eval_pulled (channel := source) (env := env) (msg := q)

/-- Exact balance forbids a missing interval even when the submitted weights
cancel. Only the number of unit queries needs a no-wrap bound. -/
theorem covered (s : MemorySnapshot) {n : Nat} {weights : fields (bank s).length SP1Field}
    {queries : ProvableVector Origin n SP1Field} (fits : n < SP1Prime)
    (ok : LogUpBalanced (ledger s weights queries)) : queries.toList ⊆ bank s := by
  intro q mem
  let msg := (toElements q).toArray
  have same (r : Origin SP1Field) : (toElements r).toArray = msg ↔ r = q :=
    Vector.toArray_inj.trans ProvableType.toElements_inj_iff
  by_contra absent
  have zero : balanceOf (List.ofFn fun i : Fin (bank s).length =>
      source.pushedIfValue weights[i] (bank s)[i]) msg = 0 := by
    have silent (xs : List (Interaction SP1Field)) (off : ∀ i ∈ xs, i.msg ≠ msg) : balanceOf xs msg = 0 := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        rw [balanceOf_cons, ite_eq_right (off a List.mem_cons_self), zero_add]
        exact ih fun i h => off i (List.mem_cons_of_mem _ h)
    apply silent
    intro a member hit
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact absent ((same (bank s)[i]).mp hit ▸ List.getElem_mem i.isLt)
  have paid := ok msg
  rw [ledger, balanceOf_append, zero, zero_add] at paid
  have pulls := ReaderCounts.balance_pulled source (fun r => r) queries.toList msg
  rw [paid, eq_comm, neg_eq_zero] at pulls
  have value := congrArg ZMod.val pulls
  rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt List.countP_le_length (by simpa using fits)), ZMod.val_zero] at value
  apply Nat.ne_of_gt _ value
  apply List.countP_pos_iff.mpr
  exact ⟨q, mem, by simp only [decide_eq_true_eq, msg]⟩

/-- Aggregate the chosen read indices. Every repeated request counts separately. -/
def weights (s : MemorySnapshot) (is : List (Fin (bank s).length)) : fields (bank s).length SP1Field :=
  Vector.ofFn fun i => (ReaderCounts.counts is)[i]

theorem fund (s : MemorySnapshot) {n : Nat} (qs : ProvableVector Origin n SP1Field)
    (is : List (Fin (bank s).length)) (reads : is.map (fun i => (bank s)[i]) = qs.toList) :
    LogUpBalanced (ledger s (weights s is) qs) := by
  rw [ledger, ← reads, List.map_map]
  simpa only [weights, Fin.getElem_fin, Vector.getElem_ofFn, Function.comp_def] using
    ReaderCounts.balanced source (fun i : Fin (bank s).length => (bank s)[i]) is

/-- The local lookup comparison against a supplied interval. -/
@[expose] def Inside (a : Word SP1Field) (r : WordIntervalRow SP1Field) : Prop :=
  Word.toNat r.lower ≤ Word.toNat a ∧ Word.toNat a < Word.toNat r.upper

private abbrev sourceTable (s : MemorySnapshot) :=
  s.memory.wordTable (p := SP1Prime) (2^45) "sp1.boot.change_source"

/-- Every funded interval supplies canonical endpoints for unsigned comparisons. -/
theorem bounds (s : MemorySnapshot) {tag : SP1Field} {r : WordIntervalRow SP1Field}
    (mem : (tag, r) ∈ bank s) : Word.isU64 r.lower ∧ Word.isU64 r.upper := by
  rcases List.mem_append.mp mem with left | right
  · obtain ⟨i, eq⟩ := List.mem_ofFn.mp left
    obtain ⟨_, rfl⟩ := Prod.mk.inj eq
    exact ⟨Word.isU64_ofBitVec64 _, Word.isU64_ofBitVec64 _⟩
  · obtain ⟨a, _, eq⟩ := List.mem_map.mp right
    obtain ⟨_, rfl⟩ := Prod.mk.inj eq
    exact ⟨Word.isU64_ofBitVec64 _, Word.isU64_ofBitVec64 _⟩

private theorem reg_read (s : MemorySnapshot) (i : Fin 32) (a : Word SP1Field) (addr : Word.isU64 a)
    (inside : Inside a (register s i).2) :
    ∃ q : MemLoc, encode q = Key.mk (register s i).1 a ∧ q.busAddress < 2^48 ∧
      Word.ofBitVec64 (s.read q) = (register s i).2.value := by
  simp only [register, Inside, endpoint_toNat i.val (by omega),
    endpoint_toNat (i.val + 1) (by omega)] at inside
  have idx : (BitVec.ofNat 5 i.val).toNat = i.val := Nat.mod_eq_of_lt i.isLt
  refine ⟨.reg (BitVec.ofNat 5 i.val), ?_, ?_, ?_⟩
  · simp only [register, encode, MemLoc.busAddress, idx, Key.mk.injEq, true_and]
    exact Word.eq_of_toNat_eq (Word.isU64_ofBitVec64 _) addr ((endpoint_toNat _ (by omega)).trans (by omega))
  · rw [MemLoc.busAddress, idx]; omega
  · simp only [MemorySnapshot.read, idx, register, Fin.getElem_fin]

private theorem word_of_read (w : Word SP1Field) (b : BitVec 64) (canonical : Word.isU64 w)
    (eq : Word.toBitVec64 w = b) : Word.ofBitVec64 b = w :=
  Word.eq_of_toBitVec64_eq (Word.isU64_ofBitVec64 _) canonical ((Word.toBitVec64_ofBitVec64 b).trans eq.symm)

private theorem address_cell (a : Nat) (bound : a + 8 ≤ 2^45 * 8) (aligned : a % 8 = 0) :
    ∃ cell : RamCell, cell.toNat * 8 = a := by
  refine ⟨BitVec.ofNat 61 (a / 8), ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ram_read (s : MemorySnapshot) (r : WordIntervalRow SP1Field) (a : Word SP1Field)
    (member : (sourceTable s).Spec r) (addr : Word.isU64 a) (aligned : Word.toNat a % 8 = 0)
    (inside : Inside a r) :
    ∃ q : MemLoc, encode q = Key.mk 1 a ∧ q.busAddress < 2^48 ∧ Word.ofBitVec64 (s.read q) = r.value := by
  obtain ⟨bound, canonical, eq⟩ := s.memory.wordTable_read (2^45) "sp1.boot.change_source"
    (by decide) r member (Word.toNat a) aligned inside
  obtain ⟨cell, address⟩ := address_cell _ bound aligned
  refine ⟨.ram cell, ?_, ?_, ?_⟩
  · simp only [encode, MemLoc.busAddress, address, Key.mk.injEq, true_and]
    exact Word.eq_of_toNat_eq (Word.isU64_ofBitVec64 _) addr (endpoint_toNat _ (by omega))
  · rw [MemLoc.busAddress, address]; omega
  · rw [MemorySnapshot.read, address]
    exact word_of_read _ _ canonical eq

/-- A canonical address within a funded interval identifies the original word,
including the distinction between register zero and the aligned word at RAM zero. -/
theorem read (s : MemorySnapshot) {k : Key SP1Field} {r : WordIntervalRow SP1Field}
    (mem : (k.ram, r) ∈ bank s) (addr : Word.isU64 k.address)
    (aligned : k.ram = 1 → Word.toNat k.address % 8 = 0) (inside : Inside k.address r) :
    ∃ q : MemLoc, encode q = k ∧ q.busAddress < 2^48 ∧ Word.ofBitVec64 (s.read q) = r.value := by
  rcases k with ⟨tag, a⟩
  rcases List.mem_append.mp mem with left | right
  · obtain ⟨i, eq⟩ := List.mem_ofFn.mp left
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact reg_read s i a addr inside
  · obtain ⟨row, member, eq⟩ := List.mem_map.mp right
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ram_read s _ a ((s.memory.wordTable_spec ..).mpr ⟨row, member, rfl⟩) addr (aligned rfl) inside

/-- A valid native location always has a source interval, including the last RAM word. -/
theorem lookup (s : MemorySnapshot) (q : MemLoc) (bound : q.busAddress < 2^48) :
    ∃ r : WordIntervalRow SP1Field, ((encode q).ram, r) ∈ bank s ∧ Inside (encode q).address r := by
  cases q with
  | reg i =>
    let j : Fin 32 := ⟨i.toNat, i.isLt⟩
    refine ⟨(register s j).2, List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩), ?_⟩
    simp only [Inside, register, encode, MemLoc.busAddress, j, endpoint_toNat i.toNat (by omega),
      endpoint_toNat (i.toNat + 1) (by omega), le_refl, Nat.lt_succ_self, and_self]
  | ram cell =>
    change cell.toNat * 8 < 2^48 at bound
    obtain ⟨r, hit, lo, hi, _⟩ := (s.memory.wordTable_span_iff (p := SP1Prime) (2^45)
      "sp1.boot.change_source" (by decide) (first := cell.toNat) (stop := cell.toNat + 1)
      (by omega) (by omega) (s.memory.readWord (cell.toNat * 8))).mpr (by
        intro i h lt
        rw [show i = cell.toNat by omega])
    refine ⟨r, ?_, ?_⟩
    · obtain ⟨a, mem, rfl⟩ := (s.memory.wordTable_spec ..).mp hit
      exact List.mem_append_right _ (List.mem_map.mpr ⟨a, mem, rfl⟩)
    · simp only [Inside, encode, MemLoc.busAddress, endpoint_toNat (cell.toNat * 8) (by omega)]
      exact ⟨lo, by omega⟩

end SP1Clean.Export.BootChangeSource
