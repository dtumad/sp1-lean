import SP1Clean.Export.BootHintSource
import SP1Clean.Native.Operations.PrivateHintSuffix
import ToClean.Air.TableRefill
import ToClean.Air.StaticPayloadCells
import Mathlib.Data.List.InsertIdx

/-! # Reconstructing the three incoming hint providers in a complete boot proof

The private queue supplies the node fields, source words and suffix occupancies.
The suffix provider checks the submitted prefix sums. Node and suffix publication
counts retain pointer order. Word publications can be submitted in any order. The other 127 native arrays retain their order.
-/

namespace SP1Clean.Export.BootExecution
open Circuit Air.Flat Machine Semantics Semantics.HintQueue FormalModel HostHintQueue PrivateSource
open NativeShard.SpatialReads.Payload
private abbrev Fp := ZMod SP1Prime
attribute [local irreducible] assembly

private theorem source_height {xs : List Bytes} (t : Table Fp) (same : t.component = sourceWord xs) :
    t.length = (sourceWordInventory (p := SP1Prime) xs).height := by
  have h := t.fixed_rows_match
  rw [same] at h
  exact h.1

private theorem source_silent {xs : List Bytes} (t : Table Fp) (same : t.component = sourceWord xs)
    (ch : RawChannel Fp) (other : ch ≠ wordChannel.toRaw) : t.interactionsWith ch = [] := by
  apply t.interactionsWith_nil_of_channel_not_mem
  rw [same]
  change ch ∉ [wordChannel.toRaw]
  simpa only [List.mem_singleton] using other

/-- Updating one provider with a different authentic distribution of field weights
preserves the full boot checker whenever every word has its original net funding. -/
theorem Witness.refillHintSource_checked {c : BootClaim} (w : Witness c) (checked : w.check = true)
    (t : Table Fp) (same : t.component = sourceWord (c.publicInputs.hints ++ w.hints)) (valid : t.Constraints)
    (funded : ∀ key, balanceOf (t.interactionsWith wordChannel.toRaw) key =
      balanceOf (((hintSourceSlot (context c w.hints w.target)).table w.rows).interactionsWith wordChannel.toRaw) key) :
    let slot := hintSourceSlot (context c w.hints w.target)
    (Witness.mk w.hints w.events w.target (slot.refill w.rows t same) : Witness c).check = true := by
  intro slot
  let ctx := context c w.hints w.target
  let rows := slot.refill w.rows t same
  simp only [Witness.check,Bool.and_eq_true,decide_eq_true_eq,ProvableType.toElements_inj_iff] at checked ⊢
  obtain ⟨obs,test⟩ := checked
  obtain ⟨fit,constraints,paid,path⟩ := (checkExecution_iff ctx w.rows w.events).mp test
  have idOld := slot.table_component w.rows
  have equalHeight := (source_height t same).trans (source_height _ idOld).symm
  refine ⟨⟨obs.1,(slot.refill_header ..).trans obs.2⟩,(checkExecution_iff ctx rows w.events).mpr
    ⟨(slot.refill_heights w.rows t same equalHeight) ▸ fit,
      slot.refill_constraints w.rows t same (lookupFree ctx) constraints valid,?_,path⟩⟩
  intro ch member key
  apply (slot.refill_balance w.rows t same ch key ?_).trans (paid ch member key)
  by_cases word : ch = wordChannel.toRaw
  · exact word ▸ funded key
  · rw [source_silent t same ch word,source_silent _ idOld ch word]

/-- Raw private submission for all three initial hint providers. The external FIFO
suffix is decoded from `source` after checking the public prefix. -/
structure HintOpening (nodes bytes count : Nat) where
  /-- The private queue and its weighted immutable word publications. -/
  source : SourcePorts nodes bytes count Fp
  /-- Submitted retirement labels, including the terminal HALT. -/
  events : List ExecutionEvent
  /-- The complete outgoing execution snapshot. -/
  target : ExecutionSnapshot
  /-- Counts in original pointer order, including physical padding. -/
  nodeCounts : List Fp
  /-- Byte totals after each allocated buffer, in immutable pointer order. -/
  suffixBytes : Suffix.TotalsAt nodes Fp
  /-- Suffix occupancy counts in original pointer order, including the empty root. -/
  suffixCounts : List Fp
  /-- The 86 native arrays preceding the node provider. -/
  beforeSource : List (List (Array Fp))
  /-- The 41 arrays following the word provider, omitting the suffix provider. -/
  afterSource : List (List (Array Fp))

namespace HintOpening
variable {nodes bytes count : Nat}

/-- Extract the external hint suffix after the public boot inputs. -/
def suffix (h : HintOpening nodes bytes count) (c : BootClaim) :=
  (hints h.source.1).drop c.publicInputs.hints.length

private def arrays (h : HintOpening nodes bytes count) (ok : (sourceCircuit nodes bytes count).Spec h.source)
    (range : InRange (hints h.source.1)) :=
  let xs := hints h.source.1
  let nodes := (sourceTable (p := SP1Prime) xs).payloadCells h.nodeCounts
  let suffixes := (Suffix.table (h.source.1,h.suffixBytes)).payloadCells h.suffixCounts
  h.beforeSource ++ nodes :: (rebuild h.source ok range (.empty Fp)).table :: h.afterSource.insertIdx 35 suffixes

private def assemble? (c : BootClaim) (hs : List Bytes) (events : List ExecutionEvent) (target : ExecutionSnapshot)
    (cells : List (List (Array Fp))) : Option (Witness c) :=
  let ctx := context c hs target
  (WitnessGeneration.assembleCells? (assembly ctx) ctx.header cells).map fun rows => ⟨hs,events,target,rows⟩

/-- Check the private word and suffix assertions and the positions of the incoming providers, then let Clean
assemble the other native tables from their untrusted arrays. -/
def decode? (h : HintOpening nodes bytes count) (c : BootClaim) : Option (Witness c) :=
  let xs := hints h.source.1
  if h.beforeSource.length = 86 ∧ c.publicInputs.hints ++ h.suffix c = xs then
    if ok : (sourceCircuit nodes bytes count).Spec h.source then
      if range : xs.length + (xs.map List.length).sum < 2^48 ∧ (Suffix.scan nodes bytes).Spec (h.source.1,h.suffixBytes) then
        assemble? c (h.suffix c) h.events h.target (h.arrays ok range.1)
      else none
    else none
  else none

/-- The whole native boot check with private source ports and the remaining 127 tables. -/
def check (h : HintOpening nodes bytes count) (c : BootClaim) : Bool :=
  (h.decode? c).any Witness.check

/-- Every accepted raw opening executes with exactly its decoded private FIFO suffix. -/
theorem sound (h : HintOpening nodes bytes count) (c : BootClaim) (ok : h.check c = true) : c.Executes (h.suffix c) := by
  rw [check, Option.any_eq_true] at ok
  obtain ⟨w,found,valid⟩ := ok
  unfold decode? at found
  dsimp only at found
  split at found <;> try contradiction
  split at found <;> try contradiction
  split at found <;> try contradiction
  unfold assemble? at found
  obtain ⟨rows,_,rfl⟩ := Option.map_eq_some_iff.mp found
  exact Witness.sound _ valid

end HintOpening

/-- Keep all other physical row arrays in their original order and extract the private source. -/
private def Witness.withOpening {c : BootClaim} (w : Witness c) {nodes bytes count : Nat}
    (x : SourcePorts nodes bytes count Fp) : HintOpening nodes bytes count :=
  let arrays := w.rows.tables.map Table.table
  let ctx := context c w.hints w.target
  ⟨x,w.events,w.target,
    StaticTable.payloadCounts NodeRecord ((hintNodeSlot ctx).table w.rows).table,
    Suffix.packTotals nodes (PrivateSource.hints x.1),
    StaticTable.payloadCounts HintNodeOccupancy.Receipt ((hintSuffixSlot ctx).table w.rows).table,
    arrays.take 86,(arrays.drop 88).eraseIdx 35⟩

/-- Project the native witness to a raw array submission at the given capacities. -/
def Witness.toHintOpening {c : BootClaim} (w : Witness c) (nodes bytes count : Nat) : HintOpening nodes bytes count :=
  w.withOpening (w.hintSource nodes bytes count)

/-- The checked suffix scan funds every physical occurrence at slot 123 from the same
opening used by the boot decoder. The vector retains repetitions and zero weights. -/
theorem Witness.hintSuffixPorts_checked {c : BootClaim} (w : Witness c) (checked : w.check = true)
    {nodes bytes : Nat} (room : Fits nodes bytes (c.publicInputs.hints ++ w.hints)) (wordCount : Nat)
    (widths : HintNodeOccupancy.SourceEncodable (c.publicInputs.hints ++ w.hints)) :
    let h := w.toHintOpening nodes bytes wordCount
    let ports := StaticTable.payloadPorts HintNodeOccupancy.Receipt ((hintSuffixSlot (context c w.hints w.target)).table w.rows)
    (Suffix.publications nodes bytes ports.length).Spec ((h.source.1,h.suffixBytes),Vector.ofFn fun i => ports[i.val]) := by
  intro h ports
  let xs := c.publicInputs.hints ++ w.hints
  let ctx := context c w.hints w.target
  let slot := hintSuffixSlot ctx
  have xsEq : PrivateSource.hints h.source.1 = xs := hints_pack room
  have fits : HintNodeOccupancy.SourceEncodable (PrivateSource.hints h.source.1) := xsEq ▸ widths
  have native := (checkExecution_iff ctx w.rows w.events).mp (Bool.and_eq_true_iff.mp checked).2
  have funded := (HintNodeOccupancy.sourceTable xs).payloadPorts_checked HintNodeOccupancy.channel
    (fun r mem _ => (HintNodeOccupancy.source_sound xs r mem).1) (HintNodeOccupancy.source_height_bound xs).2
    (slot.table w.rows) (slot.table_component w.rows) (slot.table_constraints w.rows native.2.1)
  apply (Suffix.publications_iff _ _ fits).mpr
  refine ⟨(Suffix.scan_iff _ fits).mpr ⟨valid_pack room,rfl⟩, ?_⟩
  simpa only [Vector.toList_ofFn,List.ofFn_getElem,xsEq] using funded.1

/-- Honest extraction followed by native reconstruction preserves acceptance of
the complete boot witness, including its exact event tape and public observations. -/
theorem Witness.toHintOpening_checked {c : BootClaim} (w : Witness c) (checked : w.check = true)
    {nodes bytes count : Nat} (room : Fits nodes bytes (c.publicInputs.hints ++ w.hints))
    (space : ((hintSourceSlot (context c w.hints w.target)).table w.rows).length ≤ count)
    (range : InRange (c.publicInputs.hints ++ w.hints)) : (w.toHintOpening nodes bytes count).check c = true := by
  let h := w.toHintOpening nodes bytes count
  let ctx := context c w.hints w.target
  let slot := hintSourceSlot ctx
  obtain ⟨good,xs,paid⟩ := w.hintSource_checked checked room space
  change (sourceCircuit nodes bytes count).Spec h.source at good
  change PrivateSource.hints h.source.1 = _ at xs
  have fits : InRange (PrivateSource.hints h.source.1) := xs ▸ range
  have widths : HintNodeOccupancy.SourceEncodable (PrivateSource.hints h.source.1) := by
    unfold InRange at fits
    exact ⟨by omega, by omega⟩
  have totals : (Suffix.scan nodes bytes).Spec (h.source.1,h.suffixBytes) :=
    (Suffix.scan_iff _ widths).mpr ⟨((sourceCircuit_spec h.source).mp good).1,rfl⟩
  let t := rebuild h.source good fits (.empty Fp)
  obtain ⟨idNew,valid,_,_,balance⟩ := rebuild_checked h.source good fits (.empty Fp)
  have same : t.component = sourceWord (c.publicInputs.hints ++ w.hints) := idNew.trans (congrArg sourceWord xs)
  let rows := slot.refill w.rows t same
  have accepted := w.refillHintSource_checked checked t same valid (fun key => (balance key).trans (paid key))
  have size : (w.rows.tables.map Table.table).length = 130 := by rw [List.length_map,← w.rows.same_length,table_count]
  have splitAt : h.beforeSource.length = 86 := by
    change ((w.rows.tables.map Table.table).take 86).length = 86
    simp [size]
  have suffix : h.suffix c = w.hints := by rw [HintOpening.suffix,xs,List.drop_left]
  have header : w.rows.publicInput = ctx.header := by
    simp only [Witness.check,Bool.and_eq_true,decide_eq_true_eq,ProvableType.toElements_inj_iff] at checked
    exact checked.1.2
  have made : WitnessGeneration.assembleCells? (assembly ctx) ctx.header (h.arrays good fits) = some rows := by
    apply (WitnessGeneration.assembleCells?_eq_some_iff ..).mpr
    refine ⟨(slot.refill_header ..).trans header,?_⟩
    rw [show rows.tables.map Table.table = _ from slot.refill_arrays ..]
    change (w.rows.tables.map Table.table).set 87 t.table = _
    let cells := w.rows.tables.map Table.table
    have nodeCells := (sourceTable (p := SP1Prime) (c.publicInputs.hints ++ w.hints)).payloadCells_counts nodeChannel
      (fun r h _ => (sourceTable_sound _ r h).1) (source_height_lt_uint64 _) ((hintNodeSlot ctx).table w.rows)
      ((hintNodeSlot ctx).table_component w.rows)
    have suffixCells := (HintNodeOccupancy.sourceTable (p := SP1Prime) (c.publicInputs.hints ++ w.hints)).payloadCells_counts
      HintNodeOccupancy.channel (fun r h _ => (HintNodeOccupancy.source_sound _ r h).1) (HintNodeOccupancy.source_height_bound _).2
      ((hintSuffixSlot ctx).table w.rows) ((hintSuffixSlot ctx).table_component w.rows)
    have len : cells.length = 130 := size
    have left : 86 < cells.length := by omega
    have right : 35 < (cells.drop 88).length := by rw [List.length_drop,len]; decide
    have nodeAt : ((hintNodeSlot ctx).table w.rows).table = cells[86] := (List.getElem_map ..).symm
    have suffixAt : ((hintSuffixSlot ctx).table w.rows).table = (cells.drop 88)[35] := by
      rw [List.getElem_drop]
      exact (List.getElem_map ..).symm
    simp only [HintOpening.arrays,Suffix.table_eq _ widths totals]
    change cells.set 87 t.table = cells.take 86 ++
      (sourceTable (PrivateSource.hints h.source.1)).payloadCells h.nodeCounts :: t.table ::
      ((cells.drop 88).eraseIdx 35).insertIdx 35
        ((HintNodeOccupancy.sourceTable (PrivateSource.hints h.source.1)).payloadCells h.suffixCounts)
    rw [xs,show (sourceTable (p := SP1Prime) _).payloadCells h.nodeCounts = _ from nodeCells.trans nodeAt,
      show (HintNodeOccupancy.sourceTable (p := SP1Prime) _).payloadCells h.suffixCounts = _ from suffixCells.trans suffixAt,
      List.insertIdx_eraseIdx_getElem right,List.set_eq_take_cons_drop t.table (by omega : 87 < cells.length),
      List.take_succ_eq_append_getElem left,List.append_assoc,List.singleton_append]
  have decode : h.decode? c = some (⟨w.hints,w.events,w.target,rows⟩ : Witness c) := by
    have atSlot : h.beforeSource.length = 86 ∧ c.publicInputs.hints ++ h.suffix c = PrivateSource.hints h.source.1 :=
      ⟨splitAt, suffix ▸ xs.symm⟩
    unfold InRange at fits
    simp only [HintOpening.decode?,ite_eq_left atSlot,dite_eq_left good,dite_eq_left (And.intro fits totals)]
    rw [suffix]
    change (WitnessGeneration.assembleCells? (assembly ctx) ctx.header (h.arrays good fits)).map _ = _
    rw [made]
    rfl
  change h.check c = true
  rw [HintOpening.check,decode]
  exact accepted

/-- Compile the boot trace and extract a complete private source opening within
the requested allocation. Every other native table is emitted by the usual compiler. -/
def compileHintOpening? (c : BootClaim) (nodes bytes count : Nat) (hs : List Bytes) :
    Option (HintOpening nodes bytes count) :=
  match compile? c hs with
  | none => none
  | some w => (w.hintSource? nodes bytes count).map w.withOpening

/-- Successful compilation at any sufficient allocation preserves the full release check. -/
theorem compileHintOpening?_checked {c : BootClaim} {nodes bytes count : Nat} {hs : List Bytes}
    {h : HintOpening nodes bytes count} (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (built : compileHintOpening? c nodes bytes count hs = some h) : h.check c = true := by
  unfold compileHintOpening? at built
  split at built
  next => contradiction
  next w made =>
    obtain ⟨x,found,rfl⟩ := Option.map_eq_some_iff.mp built
    obtain ⟨room,space,rfl⟩ := (w.hintSource?_eq_some_iff x).mp found
    have valid := compile?_accepted made
    exact w.toHintOpening_checked valid room space (w.hintSource_capacity valid preset).1

/-- At the existing public release budgets the raw format covers exactly the
boot language. Its source-word fields are authenticated by a circuit fixed by those budgets. -/
theorem language_iff_hintOpening (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ h : HintOpening c.limits.liveHints c.limits.liveHintBytes
      (2 ^ Nat.clog 2 ((c.limits.boundaryBytes - 125) / 8)), h.check c = true := by
  constructor
  · intro executes
    obtain ⟨w,ok⟩ := (language_iff c preset).mp executes
    obtain ⟨range,space⟩ := w.hintSource_capacity ok preset
    obtain ⟨x,got⟩ := Option.isSome_iff_exists.mp space
    obtain ⟨room,height,_⟩ := (w.hintSource?_eq_some_iff x).mp got
    exact ⟨_,w.toHintOpening_checked ok room height range⟩
  · rintro ⟨h,ok⟩
    exact ⟨h.suffix c,h.sound c ok⟩

end SP1Clean.Export.BootExecution
