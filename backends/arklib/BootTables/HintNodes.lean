import BootTables.Controls
import CleanArkLib.Slots
import SP1Clean.Export.BootHintCells
import SP1Clean.Export.BootHintSuffix
import SP1Clean.Export.BootHintSource

/-! # Initial queue nodes at public offsets

An address adder is a local polynomial relation with its own private
auxiliaries. The tape ends are linear expressions in the two byte masks.
The actual prefix is public, so appending the private suffix does not
require a variable shift.
-/

namespace SP1Clean.Export.BootTables.HintNodes
open Air.Flat Circuit Gadgets Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload SlotEnsemble CleanArkLib.TableSystem
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq
private abbrev F := ZMod SP1Prime

/-- Physical position of the one-based node identities. -/
def position := WriteMixedFixedResources.position (.hint false)

private theorem registered (ctx : InstalledAssembly.Context) (caps : Vector Nat 130) :
    ∃ b, (blocks (assembly ctx) (capacities ctx caps))[position]? = some b ∧
      b.component = HostHintQueue.source ctx.source.host.io.hints := by
  let slot := hintNodeSlot ctx
  have found : (assembly ctx).tables[position]? = some (HostHintQueue.source ctx.source.host.io.hints) :=
    (List.getElem?_eq_getElem slot.index.isLt).trans (congrArg some slot.component_eq)
  rw [← blocks_components _ (capacities ctx caps), List.getElem?_map] at found
  exact Option.map_eq_some_iff.mp found

/-- Both steps of a node use the complete arithmetic adder, including its carry bits. -/
def add (x : AddressSum.Inputs F) : Prop := ∃ aux, Gates.Holds AddressSum.circuit x aux

theorem add_eq : add = AddressSum.Spec := by
  have closed : Gates.Local (AddressSum.circuit (p := SP1Prime)) := by
    refine ⟨?_, AddressSum.interactions ..⟩
    simp [Gates.ops, AddressSum.circuit, AddressSum.main, WordRangeCheck.circuit, WordRangeCheck.main,
      ToBits.rangeCheck, ToBits.toBits, ToBits.main, Equality.main, circuit_norm]
  funext x
  exact propext (Gates.exists_iff _ closed x trivial)

variable {n : Nat}

/-- The marker vector includes the terminal boundary, even on a full tape. -/
def markers (c : BootClaim) (source : ByteChunks.Input n F) :=
  let pre := c.publicInputs.hints
  ByteChunks.weights (ByteChunks.append (ByteChunks.pack (ByteChunks.cost pre) pre) source)

/-- No argument contains the source snapshot or the decoded hint suffix. -/
def Installed (c : BootClaim) (caps : Vector Nat 130) (source : ByteChunks.Input n F) (cells : Array F)
    (next : ∀ m, BootHintShape.Bank m → Prop) : Prop :=
  let ctx := context c [] (c.boot [])
  Slots.Provider (blocks (assembly ctx) (capacities ctx caps)) position cells
    (BootHintCells.Installed add (markers c source) next)

theorem «matches» (c : BootClaim) (caps : Vector Nat 130) (ctx : InstalledAssembly.Context)
    (events : c.limits.events = ctx.limits.events) (source : ByteChunks.Input n F) (cells : SlotInput ctx caps F)
    (small : ByteChunks.cost c.publicInputs.hints + n < 2^48)
    (xs : List Bytes) (room : ByteChunks.cost xs ≤ n)
    (pack : source = ByteChunks.pack n xs)
    (same : ctx.source.host.io.hints = c.publicInputs.hints ++ xs) :
    Slots.MatchesFixed (assembly ctx) (capacities ctx caps) cells.toArray position
      (Installed c caps source cells.toArray (fun _ _ => True)) := by
  obtain ⟨b, found, component⟩ := registered ctx caps
  unfold Installed
  refine Slots.matches_provider _ _ _ _ _ _
    (slot_geometry_eq (context c [] (c.boot [])) ctx caps events) b found ?_
  intro mask
  let env := Environment.fromArray cells.toArray (.empty F)
  dsimp only
  have fit : ByteChunks.cost (c.publicInputs.hints ++ xs) ≤ ByteChunks.cost c.publicInputs.hints + n := by
    simp only [ByteChunks.cost, List.length_append, List.map_append, List.sum_append] at room ⊢
    omega
  simp only [component]
  rw [same, b.rows_eq_opened env mask, add_eq, pack]
  exact BootHintCells.installed_iff _ fit small _ (ByteChunks.weights_append_pack _ room) _ mask

/-- Physical suffix count and byte-total provider, including the empty root. -/
def suffixPosition : Nat := 123

/-- Compare the cumulative byte totals with the same authenticated lengths.
The second provider can have a different capacity from the node table. -/
def suffix (c : BootClaim) (caps : Vector Nat 130) (cells : Array F)
    (m : Nat) (bank : BootHintShape.Bank m) : Prop :=
  let ctx := context c [] (c.boot [])
  Slots.Provider (blocks (assembly ctx) (capacities ctx caps)) suffixPosition cells
    (BootHintSuffix.Installed add bank)

theorem suffix_matches (c : BootClaim) (caps : Vector Nat 130) (ctx : InstalledAssembly.Context)
    (events : c.limits.events = ctx.limits.events) (cells : SlotInput ctx caps F)
    {m : Nat} {flags : Vector F m} {bank : BootHintShape.Bank m}
    (fit : ByteChunks.cost ctx.source.host.io.hints < 2^48)
    (ok : BootHintShape.Canonical (ctx.source.host.io.hints.map List.length) flags bank) :
    Slots.MatchesFixed (assembly ctx) (capacities ctx caps) cells.toArray suffixPosition
      (suffix c caps cells.toArray m bank) := by
  let slot := hintSuffixSlot ctx
  have found : (assembly ctx).tables[suffixPosition]? =
      some (HintNodeOccupancy.source ctx.source.host.io.hints) :=
    (List.getElem?_eq_getElem slot.index.isLt).trans (congrArg some slot.component_eq)
  rw [← blocks_components _ (capacities ctx caps), List.getElem?_map] at found
  obtain ⟨b, hit, component⟩ := Option.map_eq_some_iff.mp found
  unfold suffix
  refine Slots.matches_provider _ _ _ _ _ _
    (slot_geometry_eq (context c [] (c.boot [])) ctx caps events) b hit ?_
  intro mask
  dsimp only
  simp only [component]
  rw [b.rows_eq_opened _ mask, add_eq]
  exact BootHintSuffix.installed_iff _ fit ok _ mask

private theorem jointly (c : BootClaim) (caps : Vector Nat 130) (ctx : InstalledAssembly.Context)
    (events : c.limits.events = ctx.limits.events) (source : ByteChunks.Input n F) (cells : SlotInput ctx caps F)
    (small : ByteChunks.cost c.publicInputs.hints + n < 2^48)
    (xs : List Bytes) (room : ByteChunks.cost xs ≤ n)
    (pack : source = ByteChunks.pack n xs)
    (same : ctx.source.host.io.hints = c.publicInputs.hints ++ xs) :
    Slots.MatchesGroup (assembly ctx) (capacities ctx caps) cells.toArray
      ⟨[position, suffixPosition], Installed c caps source cells.toArray (suffix c caps cells.toArray)⟩ := by
  intro masked
  have nodes := (HintNodes.matches c caps ctx events source cells small xs room pack same).fixedAt _ _ masked
  have fit : ByteChunks.cost ctx.source.host.io.hints ≤ ByteChunks.cost c.publicInputs.hints + n := by
    rw [same]
    simp only [ByteChunks.cost, List.length_append, List.map_append, List.sum_append] at room ⊢
    omega
  have bits : markers c source = Vector.ofFn fun i =>
      if i.val ∈ ByteChunks.cuts (ctx.source.host.io.hints.map List.length) then 1 else 0 := by
    rw [pack, same]
    exact ByteChunks.weights_append_pack _ room
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  rw [← nodes]
  unfold Installed Slots.Provider
  simp only [add_eq]
  rw [← exists_and_right]
  apply exists_congr
  intro b
  rw [and_assoc]
  apply and_congr_right
  intro _
  exact BootHintCells.shared_iff _ fit small _ bits _ _
    (fun _ _ ok => (suffix_matches c caps ctx events cells (fit.trans_lt small) ok).fixedAt _ _ masked) _ _

/-- Very large custom layouts keep their original provider when the combined
tape would exceed the address domain. This branch is chosen from public data. -/
def checks (c : BootClaim) (caps : Vector Nat 130) (source : ByteChunks.Input n F) (cells : Array F) :
    List Slots.FixedCheck :=
  if ByteChunks.cost c.publicInputs.hints + n < 2^48 then
    [⟨[position, suffixPosition], Installed c caps source cells (suffix c caps cells)⟩]
  else []

theorem covers {c : BootClaim} {l : Layout} (w : EditWitness c l) (good : w.Controls)
    (ctx : InstalledAssembly.Context) (events : c.limits.events = ctx.limits.events)
    (same : ctx.source.host.io.hints = c.publicInputs.hints ++ w.hints)
    (cells : SlotInput ctx l.tables F) :
    ∀ check ∈ checks c l.tables w.advice.source cells.toArray,
      Slots.MatchesGroup (assembly ctx) (capacities ctx l.tables) cells.toArray check := by
  intro check member
  unfold checks at member
  split at member
  next small =>
    obtain ⟨fit, eq⟩ := (Advice.valid_iff c w.advice).mp good.2
    have packed : w.advice.source = ByteChunks.pack l.advice.queue w.hints := congrArg Advice.source eq
    obtain rfl := List.mem_singleton.mp member
    exact jointly c l.tables ctx events _ cells small w.hints fit.1 packed same
  next => simp at member

/-- The public branch is available for every admissible release prefix. -/
theorem release_fits (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (pre : ByteChunks.cost c.publicInputs.hints ≤ c.limits.boundaryBytes) :
    ByteChunks.cost c.publicInputs.hints + (releaseLayout c).advice.queue +
      (releaseLayout c).tables[87] < SP1Prime := by
  have slots : (releaseLayout c).tables[87] ≤ 2^26 := releaseSlotBudget_hintWords c preset
  have bound : c.limits.boundaryBytes ≤ 2^29 + 124 := preset.2.2.2.2.2.2.2.2.2.1
  have cap : (releaseLayout c).advice.queue ≤ c.limits.boundaryBytes := Nat.min_le_right _ _
  have total : 2 * (2^29 + 124) + 2^26 < SP1Prime := by decide
  omega

end SP1Clean.Export.BootTables.HintNodes
