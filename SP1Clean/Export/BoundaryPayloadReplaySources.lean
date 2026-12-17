module

public import SP1Clean.Export.BoundaryPayloadMemoryReplay
public import SP1Clean.Export.BoundaryPayloadRamMeasure
import SP1Clean.Soundness.LocalCoreRowBalance

/-! # RAM payload on the original CPU, HINT_READ and refresh occurrences

Aligned ordinary rows can reorder register accesses, including repeated equal
values. Their contribution here uses their original multisets of complete pulled
and pushed messages. A HINT_READ transfer is counted exactly once through its own
incoming CPU clock; a refresh always preserves its word.
-/

public section

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore TimedGrounding HostHintReadCPU
open TraceGen.MemoryHistoryAccess
open NativeShard.SpatialReads.Payload (ramBefore)
private abbrev Pair := MemoryRecordChain.Pair SP1Prime

/-- Live-byte contribution of a complete record on the physical Memory bus. -/
@[expose] def recordCost (m : MemoryMsg SP1Field) : ℤ := payloadCost (MemoryMsg.locOf m) m.value.toBitVec64

/-- The genuine ordinary and system CPU ledger at the incoming clock of each row. -/
@[expose] def rowRamBefore (cut : ℕ) (r : RowFacts SP1Prime) : ℤ :=
  if StateMsg.timeNat r.statePull < cut then
    (r.memPushes.map recordCost).sum - (r.memPulls.map (fun mp => recordCost mp.1)).sum else 0

private theorem touch_change {cut start : ℕ} {t : Touch SP1Prime} (valid : TouchOK start t.1 t.2) :
    ramChangeAt cut (t.1.1,t.2) =
      if start < cut then recordCost t.2 - recordCost t.1.1 else 0 := by
  cases key : MemoryMsg.locOf t.2 with
  | reg index => simp [ramChangeAt, recordCost, ← valid.loc_eq, key, payloadCost]
  | ram cell =>
    have atRam (m : MemoryMsg SP1Field) (k : MemoryMsg.locOf m = .ram cell) : recordCost m =
        ((if cell.toNat < 2^45 then liveOctets m.value.toBitVec64 else 0 : ℕ) : ℤ) := by
      unfold recordCost
      rw [k]
      rfl
    rw [atRam t.2 key,atRam t.1.1 (valid.loc_eq.symm.trans key)]
    by_cases bound : cell.toNat < 2^45
    · by_cases same : t.2.value = t.1.1.value
      · simp only [ramChangeAt, key, bound, ite_true, wordChangeAt_eq, same, sub_self, ite_self]
      · have time := valid.push_kind.resolve_left (fun read => same read.1)
        rw [key,writeOffset_ram] at time
        have effect : MemoryMsg.timeNat t.2 ≤ cut ↔ start < cut := by omega
        simp only [ramChangeAt, key, bound, ite_true, wordChangeAt_eq, effect]
    · simp only [ramChangeAt, key, bound, ite_false, sub_self, ite_self]

private theorem sum_diff {A : Type*} (xs : List A) (f g : A → ℤ) :
    (xs.map fun x => f x - g x).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem aligned_row (cut : ℕ) {r original : RowFacts SP1Prime} (a : AlignedFacts r original) :
    ((rowTouches r).map fun t => ramChangeAt cut (t.1.1,t.2)).sum = rowRamBefore cut original := by
  have touchAt (t : Touch SP1Prime) (inside : t ∈ rowTouches r) :=
    @touch_change cut _ _ ((List.forall₂_iff_zip.mp a.touches).2 inside)
  unfold rowRamBefore
  by_cases earlier : StateMsg.timeNat original.statePull < cut
  · have each (t : Touch SP1Prime) (inside : t ∈ rowTouches r) :
        ramChangeAt cut (t.1.1,t.2) = recordCost t.2 - recordCost t.1.1 := by
      simpa only [a.statePull, earlier, ite_true] using touchAt t inside
    rw [List.map_congr_left each, sum_diff, ite_eq_left earlier]
    have writes : (rowTouches r).map Prod.snd = r.memPushes := List.map_snd_zip a.touches.length_eq.symm.le
    have reads : (rowTouches r).map Prod.fst = r.memPulls := List.map_fst_zip a.touches.length_eq.le
    have posts := (a.memory.pushes.map recordCost).sum_eq
    have priors := (a.memory.pulls.map recordCost).sum_eq
    rw [← writes] at posts
    rw [← reads] at priors
    simp only [List.map_map, Function.comp_def] at posts priors
    rw [posts,priors]
  · rw [ite_eq_right earlier]
    apply List.sum_eq_zero
    intro x member
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp member
    simpa only [a.statePull,earlier,ite_false] using touchAt t m

private theorem paired_sum {A B C : Type} (items : A → List B) (weight : B → ℤ) (cost : C → ℤ)
    {Rel : A → C → Prop} (single : ∀ a c, Rel a c → ((items a).map weight).sum = cost c)
    {xs : List A} {ys : List C} (paired : List.Forall₂ Rel xs ys) :
    ((xs.flatMap items).map weight).sum = (ys.map cost).sum := by
  induction paired with
  | nil => rfl
  | cons one _ ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,single _ _ one,ih]

private theorem aligned_cpu (cut : ℕ) {rows original : List (RowFacts SP1Prime)} (pairing : List.Forall₂ AlignedFacts rows original) :
    ((rows.flatMap rowTouches).map fun t => ramChangeAt cut (t.1.1,t.2)).sum =
      (original.map (rowRamBefore cut)).sum :=
  paired_sum _ _ _ (fun _ _ one => aligned_row cut one) pairing

private theorem hint_change (cut : ℕ) {row : HintReadCoverage.Row (p := SP1Prime)}
    (facts : HostRamTouches.AccessFacts (HintReadCoverage.rowInput row).ram) :
    ramChangeAt cut ((touch row).1.1,(touch row).2) = ramBefore cut (HintReadCoverage.rowInput row).ram.message := by
  let r := (HintReadCoverage.rowInput row).ram
  have within : (MemoryMsg.locOf r.pushed).busAddress < 2^48 := facts.canonical.2.2 ▸ facts.ram.2.1
  cases key : MemoryMsg.locOf r.pushed with
  | reg index => exact (ram_not_register r facts index key).elim
  | ram cell =>
    rw [key] at within
    change cell.toNat * 8 < 2^48 at within
    have bound : cell.toNat < 2^45 := by omega
    have time : MemoryMsg.timeNat r.pushed ≤ cut ↔ clkNat r.clk_high r.clockLow < cut := by
      change MemoryMsg.timeNat (HintReadCoverage.rowInput row).ram.pushed ≤ cut ↔ wordTime row < cut
      rw [facts.time]
      exact Nat.succ_le_iff
    change ramChangeAt cut (r.prior,r.pushed) = ramBefore cut r.message
    simp only [ramChangeAt, key, bound, ite_true, wordChangeAt_eq, time, ramBefore]
    rfl

variable {image : ProgramImage} {source target : ExecutionSnapshot}
variable {w : EnsembleWitness (native image source target)}

/-- Every occurrence in the accepted CPU and HINT word tables contributes the exact
signed RAM delta assigned to its retiring event; refresh rows contribute zero. -/
theorem ReplayInputs.ram_before (h : ReplayInputs w) (cut : ℕ) {rows : List (RowFacts SP1Prime)}
    (pairing : List.Forall₂ AlignedFacts rows ((LocalCore.executionRows (cpuCore w)).map (ExecutionRow.facts (cpuBoundary w).data))) :
    ((replayEntries w rows).map (ramChangeAt cut)).sum =
      ((LocalCore.executionRows (cpuCore w)).map (fun event => rowRamBefore cut (event.facts (cpuBoundary w).data))).sum +
        ((cpuWords w).map fun row => ramBefore cut (HintReadCoverage.rowInput row).ram.message).sum := by
  let z := packetSlot image source target (HostHintQueueBoundary.initial (p := SP1Prime) target.host.io.hints)
  have groups := WriteSourceRegistry.words_partition _ h.checked _ (z.table_component _) h.packet h.calls h.cursor h.words h.bytes h.cpu
    (cpuBoundary w).data (LocalCore.executionRows (cpuCore w)) (.refl _)
  change ((LocalCore.executionRows (cpuCore w)).flatMap (wordsAt (cpuBoundary w).data (cpuWords w))).Perm (cpuWords w) at groups
  have hints (r : HintReadCoverage.Row (p := SP1Prime)) (m : r ∈ (LocalCore.executionRows (cpuCore w)).flatMap (wordsAt (cpuBoundary w).data (cpuWords w))) :
      ramChangeAt cut ((touch r).1.1,(touch r).2) = ramBefore cut (HintReadCoverage.rowInput r).ram.message := by
    obtain ⟨event, _, found⟩ := List.mem_flatMap.mp m
    exact hint_change cut (h.word_touch event found).1
  have unchanged : ((LocalCore.memoryRefreshes (cpuCore w)).map (ramChangeAt cut)).sum = 0 := by
    apply List.sum_eq_zero
    intro x member
    obtain ⟨edge, found, rfl⟩ := List.mem_map.mp member
    have same := congrArg Prod.snd (LocalCore.memoryRefreshes_preserve (cpuCore w) edge found)
    change edge.1.value = edge.2.value at same
    cases key : MemoryMsg.locOf edge.2 <;> simp [ramChangeAt, key, wordChangeAt_eq,same]
  change (((((rows.flatMap rowTouches) ++ _).map (fun t => (t.1.1,t.2))) ++ LocalCore.memoryRefreshes (cpuCore w)).map _).sum = _
  simp only [List.map_append,List.sum_append,unchanged,add_zero,List.map_map,Function.comp_def]
  refine congrArg₂ (· + ·) ?_ ((congrArg List.sum (List.map_congr_left hints)).trans (groups.map _).sum_eq)
  simpa only [List.map_map,Function.comp_def] using aligned_cpu cut pairing

end SP1Clean.Export.WriteObservationAssembly
