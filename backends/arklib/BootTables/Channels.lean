/-
Authors: Devon Tuma
-/
module

public import BootTables.ChannelLayout
public import BootTables.ProviderChecks
public import CleanArkLib.InstallationChannels
public import CleanArkLib.LogUp.Ledger

/-! # The signed channels of one bounded boot assignment

The verifier uses two projections of a single message. Installed gates and
interaction sites see the field cells, including occupancy, together with the
endpoint coefficients and memory demand. The fixed providers see exactly those
rows, advice and memory edits. There is no separate trace or claimed ledger.

The public capacity counts positions, including vacant and zero-weight sites.
The local test independently enforces the natural bounds on live occurrences.
-/

@[expose] public section

open Clean

namespace SP1Clean.Export.BootTables.Channels
open Circuit Air.Flat Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload LogUpCircuit
open CleanArkLib.TableSystem.Slots
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

variable (c : BootClaim) (l : Layout)

def plan := (Parameters.program c l).plan

abbrev Index := (plan c l).Index ⊕ Auxiliary.Key

def enumerate : {ids : List (Index c l) // ∀ i, i ∈ ids} :=
  ⟨(plan c l).enumerate.val.map Sum.inl ++ Auxiliary.enumerate.val.map Sum.inr, by
    rintro (i | i)
    · exact List.mem_append_left _ (List.mem_map_of_mem ((plan c l).enumerate.property i))
    · exact List.mem_append_right _ (List.mem_map_of_mem (Auxiliary.enumerate.property i))⟩

def upper (f : Auxiliary.Key → Nat) :=
  (0 :: Auxiliary.enumerate.val.map f).max (by simp)

theorem le_upper (f : Auxiliary.Key → Nat) (i : Auxiliary.Key) : f i ≤ upper f :=
  List.le_max_of_mem (List.mem_cons_of_mem 0 (List.mem_map_of_mem (Auxiliary.enumerate.property i)))

/-- All channels can share a challenge vector, with a separate entry for each
coordinate of a given tuple. -/
def dimension := max (plan c l).dimension (upper fun i => (Auxiliary.channel i).arity + 1)

/-- This bound uses the entire public layout. It holds even before the checks. -/
def degreeBound :=
  max (plan c l).degreeBound (upper fun i => Auxiliary.capacity c l i - 1)

variable {c l}

def bind (w : EditWitness c l) : Installation SP1Field :=
  (Parameters.program c l).bind (Parameters.assignment w (GuardRead.queues w) (GuardRead.totals w))

def externalCells (w : EditWitness c l) :=
  toElements (M := FinalMemoryChange.Opening l.words) w.edits

variable (c l)

def installed : ChannelSource SP1Field (plan c l).Index (EditWitness c l) (dimension c l) :=
  let prog := Parameters.program c l
  let load (w : EditWitness c l) := prog.bind (Parameters.assignment w (GuardRead.queues w) (GuardRead.totals w))
  prog.plan.source load externalCells EditWitness.cells
    fun i => (prog.plan.position i).trans (Fin.castLEEmb (le_max_left ..))

def providers : ChannelSource SP1Field Auxiliary.Key (EditWitness c l) (dimension c l) where
  arity i := (Auxiliary.channel i).arity
  capacity := Auxiliary.capacity c l
  position i := Fin.castLEEmb ((le_upper (fun j => (Auxiliary.channel j).arity + 1) i).trans (le_max_right ..))
  prepare w :=
    let data := Auxiliary.prepare w
    Thunk.pure data.read

/-- The common source for direct scans and interactive reductions. -/
def source : ChannelSource SP1Field (Index c l) (EditWitness c l) (dimension c l) :=
  (installed c l).append (providers c l)

theorem degree_le (i : Index c l) : (source c l).capacity i - 1 ≤ degreeBound c l := by
  cases i with
  | inl i => exact ((plan c l).degree_le i).trans (le_max_left ..)
  | inr i => exact (le_upper (fun j => Auxiliary.capacity c l j - 1) i).trans (le_max_right ..)

variable {c l}

/-- Every fixed column either remains checked by its row or is assigned a
mandatory provider. The positions are justified by reduction in 'tables_iff'. -/
def replaced : List Nat := [96, 97, 86, 123, 87, 108, 105, 110]

/-- Online deterministic tests only. Neither native execution nor a balance
predicate is called here. -/
def check (w : EditWitness c l) : Bool :=
  GuardRead.check w && (Auxiliary.prepare w).check &&
    let prog := Parameters.program c l
    let s := prog.bind (Parameters.assignment w (GuardRead.queues w) (GuardRead.totals w))
    s.checkRows w.cells.toArray replaced &&
      prog.plan.checkChannels s (BootChangePorts.count w.edits) w.cells.toArray

variable (layout : Packed.Policy) (c : BootClaim) (w : EditWitness c (layout c))

private theorem tables_iff (ok : GuardRead.Ok w) :
    Public.Tables layout c w (GuardRead.queues w) (GuardRead.totals w) ↔
      Auxiliary.Valid (Auxiliary.prepare w) ∧
      (bind w).checkRows w.cells.toArray replaced = true ∧
      (plan c (layout c)).checkChannels (bind w) (BootChangePorts.count w.edits) w.cells.toArray = true ∧
      ∀ i, Balanced ((installed c (layout c)).read i w) := by
  let p := plan c (layout c)
  exact (p.holds_iff (bind w) (Public.checks layout c w (GuardRead.totals w) w.cells.toArray)
    (BootChangePorts.count w.edits) (externalCells w) w.cells rfl (Parameters.capacity_eq c (layout c) _)).trans
    (and_congr (Auxiliary.providers_iff layout c w ok) Iff.rfl)

/-- Equivalence on *all* assignments. Local failures, malformed encodings,
out-of-range capacities and unbalanced ledgers cannot be masked by a projection. -/
theorem valid_iff :
    (source c (layout c)).Valid (fun v => check v = true) w ↔ Public.Satisfies layout c w := by
  rw [GuardRead.satisfies_iff, source, ChannelSource.valid_append_iff]
  simp only [ChannelSource.Valid, check, Bool.and_eq_true, GuardRead.check_iff]
  constructor
  · rintro ⟨⟨⟨⟨good, aux⟩, rows, counts⟩, channels⟩, extra⟩
    exact ⟨good, (tables_iff layout c w good).mpr ⟨⟨aux, extra⟩, rows, counts, channels⟩⟩
  · rintro ⟨good, tables⟩
    obtain ⟨⟨aux, extra⟩, rows, counts, channels⟩ := (tables_iff layout c w good).mp tables
    exact ⟨⟨⟨⟨good, aux⟩, rows, counts⟩, channels⟩, extra⟩

/-- A deterministic ArkLib identity for every installed channel and provider
on the same opening. Field-valued sums leave the local count checks intact. -/
theorem satisfies_iff_logDerivative :
    Public.Satisfies layout c w ↔ check w = true ∧
      ∀ i, CleanArkLib.LogUp.logDerivative ((source c (layout c)).read i w) = 0 :=
  (valid_iff layout c w).symm.trans (CleanArkLib.LogUp.valid_iff_logDerivative _ _ _)

end SP1Clean.Export.BootTables.Channels
