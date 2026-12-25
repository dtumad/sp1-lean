/-
Authors: Devon Tuma
-/
module

public import BootTables.Auxiliary
public import BootTables.GuardRead

/-! # From the public providers to the seven auxiliary channels

Each deterministic part checks the same row slice as its provider. The advice
and terminal equalities come from the guards on this assignment. In particular
no additional hint suffix, RAM trace or queue endpoints can be chosen here.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.Auxiliary
open Air.Flat Circuit Gadgets Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload LogUpCircuit
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

variable {c : BootClaim} {l : Layout} (w : EditWitness c l)

private theorem ram_iff (ok : GuardRead.Ok w) :
    Terminals.Charged c l w w.cells.toArray (GuardRead.totals w) ↔
      let p := provider w Ram.position (by decide)
      let a := Ram.prepare c.image.memorySnapshot w.edits p
      a.check p.rows = true ∧ Balanced a.source ∧ Balanced a.order ∧ Balanced a.edges := by
  have small : c.limits.boundaryBytes ≤ 2^29 + 124 := ok.1.1.2.2.2.2.2.2.2.2.2.1
  rw [Terminals.charged_iff w _ ok.2.1 small ok.1.2.1.1 ok.1.2.1.2.1,
    and_iff_left (GuardRead.measured w ok.2.2.2.1), Ram.Installed,
    publicProvider_iff c l.tables Ram.position (by decide)]
  exact (Ram.prepare_iff c.image.memorySnapshot w.edits (provider w Ram.position (by decide))).symm

private theorem room (ok : GuardRead.Ok w) :
    ByteChunks.cost (c.publicInputs.hints ++ w.hints) ≤ tapeSize c l := by
  have h : ByteChunks.cost w.hints ≤ l.advice.queue :=
    ((Advice.valid_iff c w.advice).mp ok.2.1.2).1.1
  simp only [tapeSize, ByteChunks.cost, List.length_append, List.map_append, List.sum_append] at *
  omega

private theorem packed (ok : GuardRead.Ok w) :
    w.advice.source = ByteChunks.pack l.advice.queue w.hints :=
  congrArg Advice.source ((Advice.valid_iff c w.advice).mp ok.2.1.2).2

private theorem nodes_iff (ok : GuardRead.Ok w) :
    HintNodes.Installed c l.tables w.advice.source w.cells.toArray
      (HintNodes.suffix c l.tables w.cells.toArray) ↔
    HintNodes.check (lengths w) (provider w HintNodes.position (by decide))
      (provider w HintNodes.suffixPosition (by decide)) = true ∧
    Balanced (HintNodes.cuts l.tables[HintNodes.position] (HintNodes.markers c w.advice.source) (lengths w)) := by
  let tail := provider w HintNodes.suffixPosition (by decide)
  have next : HintNodes.suffix c l.tables w.cells.toArray =
      fun _ b => BootHintSuffix.Installed HintNodes.add b l.tables[HintNodes.suffixPosition]
        tail.mask.toList tail.rows := by
    funext m b
    exact propext (publicProvider_iff c l.tables HintNodes.suffixPosition (by decide) _ _)
  have fit : BootHintSpans.total (lengths w) ≤ tapeSize c l := by
    simpa only [BootHintSpans.total, lengths, List.length_map, ByteChunks.cost] using room w ok
  have small : tapeSize c l < 2^48 :=
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ok.1.2.2.1).trans (by decide)
  rw [next, HintNodes.Installed, publicProvider_iff c l.tables HintNodes.position (by decide)]
  refine (HintNodes.check_iff (lengths w) (provider w HintNodes.position (by decide)) tail
    (HintNodes.markers c w.advice.source) fit small ?_).symm
  rw [packed w ok]
  exact ByteChunks.weights_append_pack _ ((Advice.valid_iff c w.advice).mp ok.2.1.2).1.1

private theorem words_iff (ok : GuardRead.Ok w) :
    HintWords.Installed c l.tables w.advice.source w.cells.toArray ↔
    HintWords.check (c.publicInputs.hints ++ w.hints) (provider w HintWords.position (by decide)) = true ∧
    Balanced (HintWords.messages (c.publicInputs.hints ++ w.hints) l.tables[HintWords.position] (incoming w)) := by
  dsimp only [HintWords.Installed]
  rw [publicProvider_iff c l.tables HintWords.position (by decide)]
  exact (HintWords.check_iff _ (provider w HintWords.position (by decide)) (incoming w)
    (by rw [incoming, packed w ok]; exact ByteChunks.append_pack ..) (room w ok) ok.1.2.2.1).symm

private theorem snapshot_iff (ok : GuardRead.Ok w) :
    Snapshot.Installed c l.tables w.advice.target w.cells.toArray ↔
    Snapshot.check w.endpoint.remainingHints (provider w Snapshot.position (by decide)) = true ∧
    Balanced (Snapshot.messages w.endpoint.remainingHints l.tables[Snapshot.position] w.advice.target) := by
  obtain ⟨fit, eq⟩ := (Advice.valid_iff c w.advice).mp ok.2.1.2
  rw [Snapshot.Installed, publicProvider_iff c l.tables Snapshot.position (by decide)]
  exact (Snapshot.check_iff _ (provider w Snapshot.position (by decide)) w.advice.target
    (congrArg Advice.target eq) fit.2.1 ok.1.2.1.2.2.2.1).symm

private theorem blocks_iff (ok : GuardRead.Ok w) :
    Streams.Blocks c l.tables w.advice w.cells.toArray ↔
    Streams.checkBlocks c w.advice (provider w Streams.blockPosition (by decide)) = true ∧
    Balanced (Streams.messages c w.advice l.tables[Streams.blockPosition]) := by
  rw [Streams.Blocks, publicProvider_iff c l.tables Streams.blockPosition (by decide)]
  exact (Streams.blocks_iff c w.advice (provider w Streams.blockPosition (by decide))
    ok.2.1.2 ok.1.2.1.2.2.2.2.1).symm

/-- The deterministic provider checks and the seven balances characterize the
original mandatory checks, including the terminal measurements. -/
theorem providers_iff (layout : Packed.Policy) (c : BootClaim) (v : EditWitness c (layout c))
    (ok : GuardRead.Ok v) :
    (∀ check ∈ Public.checks layout c v (GuardRead.totals v) v.cells.toArray, check.valid) ↔
      Valid (prepare v) := by
  simp only [Public.checks, Packed.sharedProviders, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true]
  rw [Registers.installed_iff, ram_iff v ok, nodes_iff v ok, words_iff v ok,
    snapshot_iff v ok, blocks_iff v ok, Streams.Installed,
    publicProvider_iff c (layout c).tables Streams.position (by decide)]
  have metadata := Streams.metadata_iff c v.advice (provider v Streams.position (by decide))
  rw [Valid, all_iff]
  simp only [prepare, Bool.and_eq_true]
  constructor
  · rintro ⟨reg, ⟨ram, s, o, e⟩, ⟨nodes, cuts⟩, ⟨words, cells⟩, ⟨snap, bank⟩, streams, blocks, entries⟩
    exact ⟨⟨⟨⟨⟨⟨⟨reg, ram⟩, nodes⟩, words⟩, snap⟩, metadata.mpr streams⟩, blocks⟩, s, o, e, cuts, cells, bank, entries⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨reg, ram⟩, nodes⟩, words⟩, snap⟩, streams⟩, blocks⟩, s, o, e, cuts, cells, bank, entries⟩
    exact ⟨reg, ⟨ram, s, o, e⟩, ⟨nodes, cuts⟩, ⟨words, cells⟩, ⟨snap, bank⟩, metadata.mp streams, blocks, entries⟩

end SP1Clean.Export.BootTables.Auxiliary
