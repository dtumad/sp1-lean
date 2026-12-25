/-
Authors: Devon Tuma
-/
module

public import BootTables.HintRead
public import BootTables.RamRead
public import BootTables.RegisterRead
public import BootTables.SnapshotRead
public import BootTables.StreamRead

/-! # The auxiliary channels of a fixed boot installation

All seven ledgers are determined by the public layout and one bounded field
assignment. The readout is a verifier computation. None of the auxiliary
vectors are free messages supplied after seeing the challenge.
-/

@[expose] public section

open Clean

namespace SP1Clean.Export.BootTables.Auxiliary
open Air.Flat Circuit Gadgets Semantics FormalModel BootExecution
open LogUpCircuit
attribute [local instance 2000] FiniteField.instDecidableEq

/-- The seven additional balances required by the public fixed providers. -/
inductive Key where
  | source | order | edges | cuts | words | snapshot | blocks
deriving DecidableEq, Repr

def enumerate : {xs : List Key // ∀ i, i ∈ xs} :=
  ⟨[.source, .order, .edges, .cuts, .words, .snapshot, .blocks], by intro i; cases i <;> simp⟩

def channel : Key → RawChannel SP1Field
  | .source => BootChangeSource.source.toRaw
  | .order => BootChangeOrder.transfer.toRaw
  | .edges => BootRamEdges.channel.toRaw
  | .cuts => BootHintBalance.channel.toRaw
  | .words => BootWordCells.channel.toRaw
  | .snapshot => BootSnapshotBank.channel.toRaw
  | .blocks => BootBlockCells.channel.toRaw

def tapeSize (c : BootClaim) (l : Layout) : Nat :=
  ByteChunks.cost c.publicInputs.hints + l.advice.queue

/-- Exact physical counts, including dense tape markers and all padded positions.
Field guards for the source and order channels apply to each side individually. -/
def capacity (c : BootClaim) (l : Layout) : Key → Nat
  | .source => (BootChangeSource.bank c.image.memorySnapshot).length + l.words
  | .order => l.words + l.words
  | .edges => 2 * ((BootRamTarget.source c.image.memorySnapshot).length + l.words * 8 + l.tables[Ram.position])
  | .cuts => l.tables[HintNodes.position] + 1 + (tapeSize c l + 1)
  | .words => tapeSize c l + l.tables[HintWords.position]
  | .snapshot => l.advice.queue + l.tables[Snapshot.position]
  | .blocks => BootBlockRows.capacity c l.advice l.tables[Streams.blockPosition] + l.tables[Streams.blockPosition]

/-- The verifier can stream all seven projections from one prepared assignment. -/
structure Data (c : BootClaim) (l : Layout) where
  check : Bool
  read : (i : Key) → Input (channel i).arity (capacity c l i) SP1Field

variable {c : BootClaim} {l : Layout} (w : EditWitness c l)

def provider (pos : Nat) (lt : pos < 130) : ProviderInput l.tables[pos] :=
  providerInput c l.tables pos lt w.cells.toArray

def lengths : List Nat := (c.publicInputs.hints ++ w.hints).map List.length

def incoming : ByteChunks.Input (tapeSize c l) SP1Field :=
  ByteChunks.append (ByteChunks.pack (ByteChunks.cost c.publicInputs.hints) c.publicInputs.hints) w.advice.source

def prepare : Data c l :=
  let s := c.image.memorySnapshot
  let regs := provider w Registers.position (by decide)
  let ram := provider w Ram.position (by decide)
  let nodes := provider w HintNodes.position (by decide)
  let tail := provider w HintNodes.suffixPosition (by decide)
  let words := provider w HintWords.position (by decide)
  let snap := provider w Snapshot.position (by decide)
  let streams := provider w Streams.position (by decide)
  let blocks := provider w Streams.blockPosition (by decide)
  let edits := Ram.prepare s w.edits ram
  let hints := c.publicInputs.hints ++ w.hints
  let remaining := w.endpoint.remainingHints
  let ns := lengths w
  { check := Registers.check s w.edits regs && edits.check ram.rows &&
      HintNodes.check ns nodes tail && HintWords.check hints words && Snapshot.check remaining snap &&
      Streams.checkMetadata c w.advice streams && Streams.checkBlocks c w.advice blocks
    read := fun
      | .source => edits.source
      | .order => edits.order
      | .edges => edits.edges
      | .cuts => HintNodes.cuts l.tables[HintNodes.position] (HintNodes.markers c w.advice.source) ns
      | .words => HintWords.messages hints l.tables[HintWords.position] (incoming w)
      | .snapshot => Snapshot.messages remaining l.tables[Snapshot.position] w.advice.target
      | .blocks => Streams.messages c w.advice l.tables[Streams.blockPosition] }

/-- A deterministic reference property used to relate the original installation to
the challenge checks. The executable local checker above never decides this property. -/
def Valid (a : Data c l) : Prop :=
  a.check = true ∧ ∀ i, Balanced (a.read i)

theorem all_iff (a : Data c l) :
    (∀ i, Balanced (a.read i)) ↔
      Balanced (a.read .source) ∧ Balanced (a.read .order) ∧ Balanced (a.read .edges) ∧
      Balanced (a.read .cuts) ∧ Balanced (a.read .words) ∧ Balanced (a.read .snapshot) ∧
      Balanced (a.read .blocks) := by
  refine ⟨fun h => ⟨h _, h _, h _, h _, h _, h _, h _⟩, ?_⟩
  rintro ⟨s, o, e, c, w, t, b⟩ i
  cases i <;> assumption

end SP1Clean.Export.BootTables.Auxiliary
