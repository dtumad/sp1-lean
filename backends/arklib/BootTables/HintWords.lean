import BootTables.HintNodes
import SP1Clean.Export.BootWordCells

/-! # Immutable hint words at public offsets

The same public prefix and private byte tape drive both the node table
and the word channel. The auxiliary additions and strict comparisons are
local polynomial equations of the native Clean assertions.
-/

namespace SP1Clean.Export.BootTables.HintWords
open Air.Flat Circuit Gadgets Semantics Semantics.HintQueue Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload SlotEnsemble CleanArkLib.TableSystem
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq
private abbrev F := ZMod SP1Prime

/-- The native word table follows its node table. -/
def position := WriteMixedFixedResources.position (.hint true)

/-- Constrain the canonical integer coordinate by adding a three-limb slack. -/
def coordinate (a : fields 3 F) : Prop :=
  ∃ slack : fields 3 F, HintNodes.add ⟨a, slack, Address.ofNat (SP1Prime - 1)⟩

/-- Adjacent pairs share both their inputs with the range checks. -/
def ordered (m : Nat) (b : PackedRows.Bank WordRecord m F) : Prop :=
  (∀ i : Fin m, coordinate (b.2[i.val].pointer.map (b.1[i.val] * ·)) ∧
    coordinate (b.2[i.val].index.map (b.1[i.val] * ·))) ∧
  ∀ i : Fin (m-1), ∃ aux, Gates.Holds (WordOrder.circuit true) (BootWordCheck.pair b i) aux

theorem ordered_iff {m : Nat} (b : PackedRows.Bank WordRecord m F)
    (mask : (PrefixMask.circuit m).Spec b.1) : ordered m b ↔ BootWordCheck.check b := by
  have localOrder : Gates.Local (WordOrder.circuit (p := SP1Prime) true) :=
    ⟨WordOrder.lookups .., WordOrder.interactions ..⟩
  have eq : coordinate = BootWordCheck.coordinate := by
    unfold coordinate
    rw [HintNodes.add_eq]
    rfl
  simp only [ordered, eq, BootWordCheck.check, BootWordCheck.keys]
  apply and_congr_right
  intro bounds
  exact forall_congr' fun i =>
    Gates.exists_iff _ localOrder _ (BootWordCheck.assumptions b mask bounds i)

variable {n : Nat}

/-- The context used here is public. Only the advice and the table cells are private. -/
def Installed (c : BootClaim) (caps : Vector Nat 130) (source : ByteChunks.Input n F) (cells : Array F) : Prop :=
  let ctx := context c [] (c.boot [])
  let pre := c.publicInputs.hints
  let tape := ByteChunks.append (ByteChunks.pack (ByteChunks.cost pre) pre) source
  Slots.Provider (blocks (assembly ctx) (capacities ctx caps)) position cells
    (BootWordCells.Installed ordered tape)

theorem «matches» (c : BootClaim) (caps : Vector Nat 130) (ctx : InstalledAssembly.Context)
    (events : c.limits.events = ctx.limits.events) (source : ByteChunks.Input n F) (cells : SlotInput ctx caps F)
    (small : ByteChunks.cost c.publicInputs.hints + n + caps[87] < SP1Prime)
    (xs : List Bytes) (room : ByteChunks.cost xs ≤ n)
    (pack : source = ByteChunks.pack n xs)
    (same : ctx.source.host.io.hints = c.publicInputs.hints ++ xs) :
    Slots.MatchesFixed (assembly ctx) (capacities ctx caps) cells.toArray position
      (Installed c caps source cells.toArray) := by
  let slot := hintSourceSlot ctx
  have found : (assembly ctx).tables[position]? = some (HostHintQueue.sourceWord ctx.source.host.io.hints) :=
    (List.getElem?_eq_getElem slot.index.isLt).trans (congrArg some slot.component_eq)
  rw [← blocks_components _ (capacities ctx caps), List.getElem?_map] at found
  obtain ⟨b, hit, component⟩ := Option.map_eq_some_iff.mp found
  have cap : b.capacity = caps[87] := by
    have eq := congrArg (fun ns => ns[position]?) (blocks_capacities (assembly ctx) (capacities ctx caps))
    simp only [List.getElem?_map, hit, Option.map_some] at eq
    change some b.capacity = (capacities ctx caps).toList[87]? at eq
    simpa [capacities] using eq
  unfold Installed
  refine Slots.matches_provider _ _ _ _ _ _
    (slot_geometry_eq (context c [] (c.boot [])) ctx caps events) b hit ?_
  intro mask
  dsimp only
  have fit : ByteChunks.cost (c.publicInputs.hints ++ xs) ≤ ByteChunks.cost c.publicInputs.hints + n := by
    simp only [ByteChunks.cost, List.length_append, List.map_append, List.sum_append] at room ⊢
    omega
  simp only [component]
  rw [same, b.rows_eq_opened _ mask, pack, ByteChunks.append_pack]
  exact BootWordCells.installed_iff ordered ordered_iff _ fit (by rw [cap]; exact small) _ mask

/-- The count test is public and includes the entire allocation, even on an empty tape. -/
def checks (c : BootClaim) (caps : Vector Nat 130) (source : ByteChunks.Input n F) (cells : Array F) :
    List Slots.FixedCheck :=
  if ByteChunks.cost c.publicInputs.hints + n + caps[87] < SP1Prime then
    [⟨[position], Installed c caps source cells⟩]
  else []

theorem covers {c : BootClaim} {l : Layout} (w : EditWitness c l) (good : w.Controls) :
    let ctx := context c w.packed.hints w.packed.target
    ∀ check ∈ checks c l.tables w.advice.source w.packed.installed.toArray,
      Slots.MatchesGroup (assembly ctx) (capacities ctx l.tables) w.packed.installed.toArray check := by
  intro ctx check member
  unfold checks at member
  split at member
  next small =>
    obtain ⟨fit, eq⟩ := (Advice.valid_iff c w.advice).mp good.2
    have packed : w.advice.source = ByteChunks.pack l.advice.queue w.hints := congrArg Advice.source eq
    obtain rfl := List.mem_singleton.mp member
    exact (HintWords.matches c l.tables ctx rfl _ w.packed.installed small w.hints fit.1 packed rfl).covers _ _
  next => simp at member

end SP1Clean.Export.BootTables.HintWords
