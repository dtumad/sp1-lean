module

public import SP1Clean.Export.ShardMemoryAllocation
import SP1Clean.Proofs.Completeness.MixedMemoryRecords

/-! # Final memory values from released supervisor records

The finalizer uses the last posted word at a bus address. The chronological native
transfer proof supplies the value at that address in the outgoing Sail state.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Semantics Machine TraceGen FormalModel.Shard FormalModel.StockMemoryLedger
open InstalledAssembly (Context SP1Field)

/-- Undo the stock register/RAM address encoding on every canonical native location. -/
theorem location_busAddress (loc : MemLoc) (legal : loc.CanonicalAddress) : location loc.busAddress = loc := by
  cases loc with
  | reg i => simp [location, MemLoc.busAddress, show i.toNat < 32 from i.isLt]
  | ram cell =>
    simp only [MemLoc.CanonicalAddress] at legal
    simp [location, MemLoc.busAddress, Nat.not_lt.mpr legal.1]

private abbrev valueAt (s : ExecutionState) (loc : MemLoc) := (locContent s.sail loc).map BitVec.toNat

private def posted (xs : List (Nat × Nat × Nat)) (key : Nat) (initial : Option Nat) : Option Nat :=
  ((xs.reverse.lookup key).map Prod.fst).or initial

private theorem posted_append (xs ys : List (Nat × Nat × Nat)) (key : Nat) (initial : Option Nat) :
    posted (xs ++ ys) key initial = posted ys key (posted xs key initial) := by
  simp only [posted, List.reverse_append, List.lookup_append]
  cases ys.reverse.lookup key <;> rfl

private def postValues (xs : List (Nat × Nat × Nat)) := xs.map fun e => (e.1,e.2.1)

private theorem lookup_values (xs : List (Nat × Nat × Nat)) (key : Nat) :
    (postValues xs).lookup key = (xs.lookup key).map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨k,v,t⟩ := e
    cases h : key == k <;> simp only [postValues, List.map_cons, List.lookup_cons, h]
    · exact ih
    · rfl

private theorem posted_native (rs : List MemoryHistoryAccess) (values : LocationValues)
    (legal : MemoryAddressesCanonical rs) (loc : MemLoc) (canonical : loc.CanonicalAddress) :
    (((rs.map fun r => (r.loc.busAddress,r.pushed.toNat)).reverse.lookup loc.busAddress).or
      ((values loc).map BitVec.toNat)) = ((MemoryHistoryAccess.post values rs loc).map BitVec.toNat) := by
  induction rs generalizing values with
  | nil => rfl
  | cons r rs ih =>
    let next := Function.update values r.loc (some r.pushed)
    change _ = (MemoryHistoryAccess.post next rs loc).map BitVec.toNat
    rw [← ih next (fun a h => legal a (List.mem_cons_of_mem _ h))]
    simp only [List.map_cons, List.reverse_cons, List.lookup_append]
    generalize (List.map _ rs).reverse.lookup loc.busAddress = result
    cases result with
    | some => rfl
    | none =>
      by_cases eq : loc = r.loc
      · subst loc; simp [next]
      · have ne : loc.busAddress ≠ r.loc.busAddress := fun h =>
          eq (MemLoc.busAddress_injective_of_canonical canonical (legal r List.mem_cons_self) h)
        simp [next, eq, ne]

private theorem batch_postValues {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    (rows : List MixedCompiledRow) (i : Fin rows.length) :
    postValues (stockActivity rows[i] ((HintReadTransfers.rowsAt? image source events i).getD [])).posts =
      (MixedMemoryHistory.batch image source events rows i).map fun r => (r.loc.busAddress,r.pushed.toNat) := by
  simp only [stockActivity, postValues, MixedMemoryHistory.batch, List.map_append, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro entry mem
  rw [MixedMemoryHistory.rowsAt_hint_address run mem]
  rfl

/-- Looking up the most recent stock post at a register or RAM address gives the actual
outgoing value. Without a post the initial word is preserved, including an absent word. -/
theorem retirement_posted_value {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {groups out} (found : SparseTape.retirements? image source events = some (groups,out))
    (loc : MemLoc) (canonical : loc.CanonicalAddress) :
    let posts := groups.flatMap fun g => (stockActivity g.instruction g.words).posts
    ((posts.reverse.lookup loc.busAddress).map Prod.fst).or ((locContent source.realize.sail loc).map BitVec.toNat) =
      (locContent target.realize.sail loc).map BitVec.toNat := by
  obtain ⟨rows,routed,_⟩ := admissibleExecution_routeMixedRows run
  obtain ⟨_,_,transfer,_⟩ := MixedMemoryHistory.records run routed
  let posts := groups.flatMap fun g => (stockActivity g.instruction g.words).posts
  have same : postValues posts = (MixedMemoryHistory.stream image source events rows).map fun r =>
      (r.loc.busAddress,r.pushed.toNat) := by
    have eventsEq := congrArg (List.flatMap Activity.posts) (stockActivities_of_retirements run routed found)
    have ordered : posts = _ := (List.flatMap_map ..).symm.trans eventsEq
    rw [ordered]
    simp only [postValues, MixedMemoryHistory.stream, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr
    intro i _
    exact batch_postValues run rows i
  have values := lookup_values posts.reverse loc.busAddress
  rw [show postValues posts.reverse = (postValues posts).reverse from List.map_reverse, same] at values
  change ((posts.reverse.lookup loc.busAddress).map Prod.fst).or _ = _
  rw [← values, posted_native _ _ (MixedMemoryHistory.canonical run routed) loc canonical, transfer.post_eq]

private structure MemoryWrites (source target : ExecutionState) (acts : List Activity) : Prop where
  keys : ∀ a ∈ acts, ∀ k, k ∈ a.touched ∨ (∃ v, (k,v) ∈ a.hints) →
    ∃ loc : MemLoc, loc.CanonicalAddress ∧ loc.busAddress = k
  values : ∀ loc : MemLoc, loc.CanonicalAddress →
    posted (acts.flatMap Activity.posts) loc.busAddress (valueAt source loc) = valueAt target loc

private theorem MemoryWrites.nil (s : ExecutionState) : MemoryWrites s s [] :=
  ⟨by simp, fun _ _ => rfl⟩

private theorem MemoryWrites.append {s t u : ExecutionState} {left right : List Activity}
    (h : MemoryWrites s t left) (h' : MemoryWrites t u right) : MemoryWrites s u (left ++ right) where
  keys a ha := (List.mem_append.mp ha).elim (h.keys a) (h'.keys a)
  values loc valid := by rw [List.flatMap_append, posted_append, h.values loc valid, h'.values loc valid]

private theorem retirement_writes {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {groups out} (found : SparseTape.retirements? image source events = some (groups,out)) :
    MemoryWrites source.realize target.realize (groups.map fun g => stockActivity g.instruction g.words) := by
  refine ⟨?_, fun loc legal => ?_⟩
  · obtain ⟨rows,routed,_⟩ := admissibleExecution_routeMixedRows run
    rw [stockActivities_of_retirements run routed found]
    rintro a ha k hk
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    have key (r : MemoryHistoryAccess) (hr : r ∈ MixedMemoryHistory.batch image source events rows i) :
        ∃ loc : MemLoc, loc.CanonicalAddress ∧ loc.busAddress = r.loc.busAddress :=
      ⟨r.loc, MixedMemoryHistory.canonical run routed r (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hr⟩),rfl⟩
    rcases hk with cpu | ⟨v,chunk⟩
    · obtain ⟨r,mem,rfl⟩ := List.mem_map.mp cpu
      exact key r (List.mem_append_left _ mem)
    · obtain ⟨entry,mem,pair⟩ := List.mem_map.mp (List.mem_of_mem_take chunk)
      have addr := MixedMemoryHistory.rowsAt_hint_address run mem
      rw [← (Prod.mk.inj pair).1, ← addr]
      exact key _ (List.mem_append_right _ (List.mem_map_of_mem mem))
  · rw [List.flatMap_map]
    exact retirement_posted_value run found loc legal

private theorem refresh_writes {s : ExecutionSnapshot} {activity : Activity} (found : registerRefresh? s = some activity) :
    MemoryWrites s.realize s.realize [activity] := by
  let fetch (k : Nat) : Option (Nat × Nat × Nat) := do
    let value ← s.sail.locationValues (.reg (BitVec.ofNat 5 k))
    return (k,value.toNat,s.clock - 1)
  obtain ⟨posts, made, built⟩ := Option.bind_eq_some_iff.mp found
  change (List.range 32).mapM fetch = some posts at made
  cases Option.some.inj built
  refine ⟨?_, ?_⟩
  · rintro a ha k (hk | ⟨_,hk⟩) <;> cases List.mem_singleton.mp ha
    · have bound : k < 32 := List.mem_range.mp hk
      exact ⟨.reg (.ofNat 5 k), trivial, Nat.mod_eq_of_lt bound⟩
    · contradiction
  · intro loc legal
    change posted (posts ++ []) loc.busAddress _ = _
    rw [List.append_nil]
    simp only [posted]
    cases hit : posts.reverse.lookup loc.busAddress with
    | none => rfl
    | some v =>
      obtain ⟨before, after, splitAt, _⟩ := List.lookup_eq_some_iff.mp hit
      have mem : (loc.busAddress,v) ∈ posts := List.mem_reverse.mp (by rw [splitAt]; simp)
      obtain ⟨i,inside,atRow⟩ := List.getElem_of_mem mem
      obtain ⟨len,all⟩ := List.forall₂_iff_get.mp ((List.mapM_option_eq_some_iff ..).mp made)
      have inRegs : i < (List.range 32).length := len ▸ inside
      have atKey := all i inRegs inside
      simp only [List.get_eq_getElem,List.getElem_range,atRow] at atKey
      obtain ⟨value,read,same⟩ := Option.bind_eq_some_iff.mp atKey
      change some (i,value.toNat,s.clock - 1) = some (loc.busAddress,v) at same
      have k := (Prod.mk.inj (Option.some.inj same)).1
      have bound : i < 32 := by simpa using inRegs
      have back : (.reg (BitVec.ofNat 5 i) : MemLoc).busAddress = loc.busAddress := (Nat.mod_eq_of_lt bound).trans k
      cases MemLoc.busAddress_injective_of_canonical (left := .reg (BitVec.ofNat 5 i)) trivial legal back
      rw [SailSnapshot.locationValues_eq] at read
      have val := congrArg Prod.fst (Prod.mk.inj (Option.some.inj same)).2
      change some v.1 = (locContent s.sail.realize (.reg (.ofNat 5 i))).map BitVec.toNat
      rw [read, ← val]
      rfl

private theorem batch_writes {image : ProgramImage} {p : Context × List ExecutionEvent} {i : Nat} {acts : List Activity}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image p.1.source p.1.target p.2)
    (found : stockBatch? image (p,i) = some acts) : MemoryWrites p.1.source.realize p.1.target.realize acts := by
  obtain ⟨_,routed,_⟩ := admissibleExecution_routeMixedRows run
  obtain ⟨_,_,built,_⟩ := SparseTape.retirements?_of_admissible run routed
  have transfer := retirement_writes run built
  by_cases first : i = 0
  · simp [stockBatch?, built, first] at found
    exact found ▸ transfer
  · cases refresh : registerRefresh? p.1.source with
    | none => simp [stockBatch?, built, first, refresh] at found
    | some a =>
      simp [stockBatch?, built, first, refresh] at found
      exact found ▸ (refresh_writes refresh).append transfer

private theorem chain_writes {image : ProgramImage} {banks : CommitmentStatement} {source target : ExecutionSnapshot}
    {pieces : List (Context × List ExecutionEvent)} (chain : AdmittedChain image banks source pieces target)
    (budget : ∀ p ∈ pieces, p.1.limits.LE InstalledAssembly.fixedProviderPreset)
    (index : Nat) {batches : List (List Activity)}
    (made : ((pieces.filter fun p => !p.2.isEmpty).zipIdx index).mapM (stockBatch? image) = some batches) :
    MemoryWrites source.realize target.realize batches.flatten := by
  induction pieces generalizing source index batches with
  | nil =>
    have same := (ExecutionSnapshot.equivalent_iff ..).mp chain
    cases Option.some.inj made
    exact same ▸ MemoryWrites.nil source.realize
  | cons p ps ih =>
    obtain ⟨imageEq,_,joined,head,rest⟩ := chain
    have before := (ExecutionSnapshot.equivalent_iff ..).mp joined
    have run := head.1.1.mono ((budget p List.mem_cons_self).trans InstalledAssembly.fixedProviderPreset_le_native)
    rw [imageEq] at run
    have tail := ih rest (fun q h => budget q (List.mem_cons_of_mem _ h))
    rw [before]
    by_cases quiet : p.2 = []
    · simp only [List.filter_cons, quiet, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at made
      have still := run.1.2.replay
      rw [quiet] at still
      have same := Option.some.inj still
      rw [same]
      exact tail index made
    · have active : (!p.2.isEmpty) = true := by simpa
      simp only [List.filter_cons, active, ↓reduceIte, List.zipIdx_cons, List.mapM_cons] at made
      obtain ⟨a,one,built⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨as,more,h⟩ := Option.bind_eq_some_iff.mp built
      cases Option.some.inj h
      exact (batch_writes run one).append (tail _ more)

private theorem loaded_location {image : ProgramImage} (valid : image.Valid) {k : Nat} (member : k ∈ image.loadedWordAddresses) :
    ∃ loc : MemLoc, loc.CanonicalAddress ∧ loc.busAddress = k := by
  obtain ⟨b,mem,rfl⟩ := List.mem_map.mp member
  have bounds : 2^16 ≤ b.1.toNat ∧ b.1.toNat < 2^48 := valid.2.2.2.2.1 b mem
  let cell := BitVec.ofNat 61 (b.1.toNat / 8)
  have addr : (MemLoc.ram cell).busAddress = b.1.toNat / 8 * 8 := by
    simp only [cell, MemLoc.busAddress, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b.1.toNat / 8 < 2^61)]
  refine ⟨.ram cell, ?_, addr⟩
  change 32 ≤ (MemLoc.ram cell).busAddress ∧ (MemLoc.ram cell).busAddress < 2^48
  rw [addr]
  omega

/-- The realized supervisor boot value at a canonical address is the original
program word. For a register the reserved address range reads as zero. -/
theorem bootSource_word (image : ProgramImage) (valid : image.Valid) (input : HostInputs)
    (loc : MemLoc) (canonical : loc.CanonicalAddress) :
    (locContent (bootSource image input).realize.sail loc).map BitVec.toNat =
      some (image.initialMemory.readWord loc.busAddress).toNat := by
  rw [bootSource_eq, image.executionBootSnapshot_realize]
  cases loc with
  | ram cell =>
    have addr := Soundness.RamCell.baseAddr_toNat cell
    have upper := canonical.2
    have bound : cell.baseAddr.toNat + 8 ≤ 2^48 := by rw [addr]; omega
    change (ramWord64? image.initialSailState cell.baseAddr).map BitVec.toNat = _
    rw [image.initialSailState_word _ bound, addr]
    rfl
  | reg i =>
    have small : i.toNat < 32 := i.isLt
    have bytes : image.initialMemory.wordBytes i.toNat = Vector.replicate 8 0 := by
      apply Vector.ext
      intro n hn
      simp only [ByteMemory.wordBytes, Vector.getElem_ofFn, Vector.getElem_replicate]
      apply image.initialMemory_zero
      · intro row hr j
        have lower : 2^16 ≤ row.1.toNat := (valid.2.1 row hr).2.1.1
        omega
      · intro b hb
        have lower : 2^16 ≤ b.1.toNat := (valid.2.2.2.2.1 b hb).1
        omega
    change (image.initialSailState.get_reg? i).map BitVec.toNat = some (image.initialMemory.readWord i.toNat).toNat
    rw [image.initialSailState_registersZero i, ByteMemory.readWord, bytes]
    rfl

/-- Every finalizer of an admitted supervisor boot chain opens its outgoing Sail word.
The global worker's key set includes untouched ELF words and occupied hint chunks.
Register refreshes across CPU cuts preserve the word that later records inherit. -/
theorem piecesInventory?_opens {image : ProgramImage} (valid : image.Valid) (input : HostInputs)
    {banks : CommitmentStatement} {target : ExecutionSnapshot} {pieces : List (Context × List ExecutionEvent)}
    (chain : AdmittedChain image banks (bootSource image input) pieces target)
    (budget : ∀ p ∈ pieces, p.1.limits.LE InstalledAssembly.fixedProviderPreset)
    {inv : Inventory} (found : piecesInventory? image pieces = some inv) (chunks : List Rows)
    (lanes : ∀ lane, chunks.flatMap (· lane) = inv.rows lane) : opensInventory target inv chunks = true := by
  apply (opensInventory_iff ..).mpr
  refine ⟨lanes .init,lanes .finalize,?_⟩
  obtain ⟨batches,made,rfl⟩ := Option.map_eq_some_iff.mp found
  let acts := batches.flatten
  let all := collectActivity acts
  have writes := chain_writes chain budget 0 made
  intro e member
  obtain ⟨key,last⟩ := (all.final_membership image.loadedWordAddresses (fun k => (image.initialMemory.readWord k).toNat) e).mp member
  obtain ⟨loc,legal,address⟩ : ∃ loc : MemLoc, loc.CanonicalAddress ∧ loc.busAddress = e.key := by
    rcases (all.mem_keys _ _).mp key with touched | loaded | ⟨v,hint⟩
    · obtain ⟨a,listed,used⟩ := List.mem_flatMap.mp touched
      exact writes.keys a listed e.key (.inl used)
    · exact loaded_location valid loaded
    · obtain ⟨a,listed,used⟩ := List.mem_flatMap.mp hint
      exact writes.keys a listed e.key (.inr ⟨v,used⟩)
  rw [← address, location_busAddress loc legal]
  refine ⟨rfl, MemLoc.busAddress_lt_two_pow_48 legal, ?_⟩
  have read := writes.values loc legal
  have start : valueAt (bootSource image input).realize loc = some (image.initialMemory.readWord loc.busAddress).toNat :=
    bootSource_word image valid input loc legal
  rw [start,address] at read
  change posted all.posts e.key _ = _ at read
  change valueAt target.realize loc = some e.value
  rw [← read]
  unfold posted
  cases hit : all.posts.reverse.lookup e.key with
  | none => exact congrArg (fun p : Nat × Nat => some p.1) (by simpa only [hit, Option.getD_none] using last.symm)
  | some v => exact congrArg (fun p : Nat × Nat => some p.1) (by simpa only [hit, Option.getD_some] using last.symm)

/-- The memory streams produced at arbitrary cuts and in either placement pass the
stock inventory checker for a bounded native execution starting at ELF boot. -/
theorem partition_opensInventory {ctx : Context} (input : HostInputs)
    (boot : ctx.source = bootSource ctx.image input) {events : List ExecutionEvent}
    (run : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {cuts : List Nat} {pieces inv}
    (partition : partition? ctx events cuts = some pieces) (found : piecesInventory? ctx.image pieces = some inv)
    (chunks : List Rows) (lanes : ∀ lane, chunks.flatMap (· lane) = inv.rows lane) :
    opensInventory ctx.target inv chunks = true := by
  obtain ⟨made,built,_,_,limits,chain⟩ := partition_admitted ctx events cuts run
  cases Option.some.inj (partition.symm.trans built)
  rw [boot] at chain
  exact piecesInventory?_opens run.1.1.1.1.1.1 input chain (fun p hp => (limits p hp).symm ▸ preset) found chunks lanes

end SP1Clean.Export.NativeShard.SpatialReads.Payload
