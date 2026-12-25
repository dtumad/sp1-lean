/-
Authors: Devon Tuma
-/
module

public import BootTables.EditGates
public import BootTables.RamGates
public import BootTables.Ram
public import BootTables.ProviderInput
public import ToClean.Air.ProviderRead
public import ToClean.Air.LedgerInput

/-! # Three signed RAM channels from one edit opening

Reconstruct the interval indices, sorted edits, byte lanes and target partition
without running the ELF. Check each local assertion with generated Clean witnesses,
then expose exactly the three remaining balances. The source snapshot, edit capacity
and physical RAM capacity fix their lengths even on malformed openings.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.Ram
open Air.Flat Circuit Semantics FinalMemoryChange BootRamShape CleanArkLib.TableSystem
attribute [local instance 2000] FiniteField.instDecidableEq

variable {n m : Nat}

private def partition (t : ByteMemory) (mask : Vector SP1Field m) : BootRamShape.Input m SP1Field :=
  let rs := t.intervals (2^48)
  let rows := rs.map active ++ List.replicate (m - rs.length) blank
  (mask, if h : rows.length = m then ⟨rows.toArray, by simpa using h⟩ else Vector.replicate m blank)

private theorem partition_eq (t : ByteMemory) (mask : Vector SP1Field m)
    {bank : BootRamShape.Input m SP1Field} (canonical : BootRamTarget.Canonical t bank)
    (same : bank.1.toList = mask.toList) : partition t mask = bank := by
  obtain ⟨bits, es⟩ := bank
  have eq : bits = mask := Vector.toList_inj.mp same
  subst bits
  have table : es.toList = _ := canonical.2.2.2
  simp only [partition, ← table, Vector.length_toList, ↓reduceDIte, Vector.toArray_toList, Vector.mk_toArray]

/-- All the intermediate data here are computed before any challenge is used. -/
structure Read (s : MemorySnapshot) (n m : Nat) where
  edit : BootChangeCheck.Input n SP1Field
  counts : BootChangeCheck.Counts s SP1Field
  bytes : ProvableVector BootRamBytes.Witness n SP1Field
  bank : BootRamShape.Input m SP1Field

variable (s : MemorySnapshot) (words : Opening n SP1Field) (p : ProviderInput m)

/-- The bank depends on the original edit order. It shares the physical occupancy mask. -/
def prepare : Read s n m :=
  let a := BootChangeCheck.supply s words
  let target := (s.applyPatch (BootChangeCheck.entries words)).memory
  ⟨a.1, a.2, BootRamBytes.supply s words, partition target p.mask⟩

namespace Read

variable {s : MemorySnapshot} (a : Read s n m)

/-- Byte lanes share the same old intervals as the source reads. -/
abbrev lanes : BootRamBytes.Input n SP1Field := (a.edit.1, a.bytes)

/-- No ledger tests occur in the local checks. The field bound is per side. -/
def check (rows : List (Array SP1Field)) : Bool :=
  decide (n < SP1Prime) && Gates.check (BootChangeCheck.circuit n) a.edit &&
    Gates.check (BootRamBytes.circuit n) a.lanes &&
    Gates.check (BootRamShape.circuit m) a.bank &&
    StaticTable.checkWiring a.bank.1 (fun i => BootRamCells.tagged a.bank.2[i.val]) rows

/-- The public bank supplies one weighted row per interval and one pull per slot. -/
def source : LogUpCircuit.Input BootChangeSource.source.toRaw.arity
    ((BootChangeSource.bank s).length + n) SP1Field :=
  LogUpCircuit.ofLedger BootChangeSource.source.toRaw _
    (BootChangeSource.ledger s a.counts (BootChangeRows.queries a.edit.1)) (by
      simp [BootChangeSource.ledger]) (by
      intro r mem
      rcases List.mem_append.mp mem with left | right
      · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp left
        rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp right
        rfl)

/-- Vacancies are included on both sides of the sorted permutation. -/
def order : LogUpCircuit.Input BootChangeOrder.transfer.toRaw.arity (n + n) SP1Field :=
  LogUpCircuit.ofLedger BootChangeOrder.transfer.toRaw _ (BootChangeOrder.ledger a.edit.1.1 a.edit.2)
    (by simp [BootChangeOrder.ledger]) (by
      intro r mem
      rcases List.mem_append.mp mem with h | h <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp h <;> rfl)

private theorem edges_length (reverse : Bool) (rows : List (MemoryIntervalRow SP1Field)) :
    (BootRamEdges.ledger reverse rows).length = 2 * rows.length := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [BootRamEdges.ledger, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem edges_channel (reverse : Bool) (rows : List (MemoryIntervalRow SP1Field)) :
    ∀ r ∈ BootRamEdges.ledger reverse rows, r.channel = BootRamEdges.channel.toRaw := by
  intro r mem
  obtain ⟨_, _, edge⟩ := List.mem_flatMap.mp mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
  rcases edge with rfl | rfl <;> rfl

/-- Two endpoints per public source interval, edit byte and target slot. -/
def edges : LogUpCircuit.Input (BootRamEdges.channel (p := SP1Prime)).toRaw.arity
    (2 * ((BootRamTarget.source s).length + n * 8 + m)) SP1Field :=
  LogUpCircuit.ofLedger BootRamEdges.channel.toRaw _
    (BootRamEdges.ledger false (BootRamTarget.source s ++ BootRamBytes.rows a.lanes) ++
      BootRamEdges.ledger true (a.bank.2.toList.map Prod.snd))
    (by simp only [List.length_append, edges_length, BootRamBytes.rows_length, List.length_map,
        Vector.length_toList, Nat.mul_add])
    (List.forall_mem_append.mpr ⟨edges_channel _ _, edges_channel _ _⟩)

theorem check_iff (rows : List (Array SP1Field)) :
    a.check rows = true ∧ LogUpCircuit.Balanced a.source ∧ LogUpCircuit.Balanced a.order ∧
      LogUpCircuit.Balanced a.edges ↔
    BootChangeCheck.Valid s a.edit a.counts ∧ BootRamTarget.Valid s a.lanes a.bank ∧
      ∃ cs, BootRamCells.Wired a.bank cs rows := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq,
    Gates.check_iff _ (EditGates.circuit_local n) _ (BootChangeCheck.assumptions a.edit),
    Gates.check_iff _ (RamGates.bytes_local n) _ (BootRamBytes.assumptions a.lanes),
    Gates.check_iff _ (RamGates.shape_local m) _ (BootRamShape.assumptions a.bank),
    StaticTable.checkWiring_iff, source, order, edges, LogUpCircuit.ofLedger_balanced,
    BootChangeCheck.Valid, BootRamTarget.Valid, BootRamCells.Wired]
  tauto

end Read

/-- Equivalence for every possible physical input, prior to checking the other tables. -/
theorem prepare_iff :
    let a := prepare s words p
    a.check p.rows = true ∧ LogUpCircuit.Balanced a.source ∧ LogUpCircuit.Balanced a.order ∧
      LogUpCircuit.Balanced a.edges ↔ BootRamCells.Installed s words m p.mask.toList p.rows := by
  dsimp only
  rw [Read.check_iff]
  constructor
  · rintro ⟨edit, ram, cs, wired⟩
    exact ⟨_, _, _, _, _, cs, edit, ram, rfl, wired, trivial⟩
  · rintro ⟨intervals, order, counts, bank, bytes, cs, edit, ram, bits, wired, _⟩
    have canonical := (BootRamTarget.accepts_iff edit bank).mp ⟨bytes, ram⟩
    have supplied := BootChangeCheck.supply_valid (s := s) (words := words) ⟨_, _, _, edit⟩
    have eq := partition_eq _ p.mask canonical bits
    change (prepare s words p).bank = bank at eq
    rw [eq]
    exact ⟨supplied, BootRamTarget.supply_valid supplied canonical, cs, wired⟩

end SP1Clean.Export.BootTables.Ram
