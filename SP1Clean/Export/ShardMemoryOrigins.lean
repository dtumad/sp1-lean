module

public import SP1Clean.Export.ShardGlobalInteractions
public import SP1Clean.Semantics.Execution.ElfMemory
public import SP1Clean.FormalModel.Contracts.StockProgramSetup
import SP1ToMathlib.ListChronology

/-! # The two ends of each supervisor Global memory history

Program setup supplies the loaded addresses. The initializers supply the remaining
addresses, and each address has one finalizer. The statements below keep the original
address, word and timestamp before the Global chip hashes them.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Semantics FormalModel.StockMemoryLedger FormalModel.StockGlobalInteraction

/-- Initial messages contributed by the supervisor ELF itself, including allocated zeros. -/
@[expose] def setupMemoryEvents (image : ProgramImage) : List Event :=
  image.loadedWordMap.map fun (k,v) => ⟨k,v.toNat,0⟩

private theorem setupMemoryEvents_messages (image : ProgramImage) :
    (setupMemoryEvents image).map (message .finalize) = FormalModel.StockProgramSetup.messages image none := by
  simp [setupMemoryEvents, FormalModel.StockProgramSetup.messages, message, List.map_map, Function.comp_def]

private theorem mem_setup (image : ProgramImage) (e : Event) :
    e ∈ setupMemoryEvents image ↔ e.key ∈ image.loadedWordAddresses ∧
      e.value = (image.loadedBytes.readWord e.key).toNat ∧ e.clock = 0 := by
  constructor
  · rintro h
    obtain ⟨⟨k,v⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨listed,rfl⟩ := (image.mem_loadedWordMap ..).mp mem
    exact ⟨listed,rfl,rfl⟩
  · rintro ⟨mem,word,clock⟩
    refine List.mem_map.mpr ⟨(e.key,image.loadedBytes.readWord e.key),(image.mem_loadedWordMap ..).mpr ⟨mem,rfl⟩,?_⟩
    cases e
    simp_all

private theorem setup_keys_nodup (image : ProgramImage) : ((setupMemoryEvents image).map Event.key).Nodup := by
  simpa only [setupMemoryEvents, List.map_map, Function.comp_def] using image.loadedWordMap_keys_nodup

private theorem loaded_not_register (image : ProgramImage) (valid : image.Valid) {k : Nat}
    (loaded : k ∈ image.loadedWordAddresses) : 32 ≤ k := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp loaded
  have lower : 2^16 ≤ b.1.toNat := (valid.2.2.2.2.1 b hb).1
  change 32 ≤ b.1.toNat / 8 * 8
  omega

/-- The word that opens an address's Global history. Setup contributes an ELF word,
touched registers start at zero, and other addresses use the last occupied hint or zero. -/
@[expose] def memoryOrigin (image : ProgramImage) (activity : Activity) (k : Nat) : Event :=
  ⟨k, if k ∈ image.loadedWordAddresses then (image.initialMemory.readWord k).toNat
      else if k < 32 ∧ k ∈ activity.touched then 0 else (activity.hints.reverse.lookup k).getD 0, 0⟩

/-- Every required address opens exactly once, from either program setup or a physical
initializer. The permutation preserves word values and timestamps as well as keys. -/
theorem memoryOrigins_perm {file : ByteArray} {image : ProgramImage} (loaded : Elf.supervisor? file = some image)
    (activity : Activity) :
    let keys := image.loadedWordAddresses
    let inv := activity.inventory keys (fun k => (image.initialMemory.readWord k).toNat)
    (setupMemoryEvents image ++ inv.initial).Perm ((activity.keys keys).map (memoryOrigin image activity)) := by
  dsimp only
  obtain ⟨p,parsed,_,same⟩ := (Elf.supervisor?_eq_some_iff ..).mp loaded
  obtain ⟨_,_,_,_,_,_,valid,_⟩ := (Elf.load?_eq_some_iff ..).mp parsed
  rw [same] at valid
  let keys := image.loadedWordAddresses
  let inv := activity.inventory keys (fun k => (image.initialMemory.readWord k).toNat)
  have initial (e : Event) : e ∈ inv.initial ↔ e.key ∈ activity.keys keys ∧ e.key ∉ keys ∧
      e = memoryOrigin image activity e.key := by
    rw [activity.initial_membership]
    by_cases present : e.key ∈ keys
    · have high := loaded_not_register image valid present
      simp [keys] at present
      simp [keys, present, show ¬e.key < 32 by omega]
    · cases e with
      | mk k v t =>
        change k ∉ image.loadedWordAddresses at present
        by_cases reg : k < 32 ∧ k ∈ activity.touched <;> simp [keys,memoryOrigin,present,reg,and_comm]
  have setup (e : Event) : e ∈ setupMemoryEvents image ↔ e.key ∈ keys ∧ e = memoryOrigin image activity e.key := by
    rw [mem_setup]
    by_cases present : e.key ∈ keys <;> cases e <;>
      simp_all [memoryOrigin, keys, Elf.supervisor_memory_word loaded]
  have unique := activity.keys_nodup keys
  have initialKeys : (inv.initial.map Event.key).Nodup := by
    rw [activity.initial_keys]
    exact unique.filter _
  have disjoint : (setupMemoryEvents image).Disjoint inv.initial := by
    intro e hs hi
    exact (initial e |>.mp hi).2.1 (setup e |>.mp hs).1
  have originKey (k : Nat) : (memoryOrigin image activity k).key = k := rfl
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨(setup_keys_nodup image).of_map _,
    initialKeys.of_map _, fun _ hx _ hy eq => disjoint hx (eq ▸ hy)⟩)
    (unique.map (fun {x y} h => by simpa only [originKey] using congrArg Event.key h))).mpr
  intro e
  rw [List.mem_append, initial, setup, List.mem_map]
  constructor
  · rintro (⟨mem,h⟩ | ⟨mem,_,h⟩)
    · exact ⟨e.key,(activity.mem_keys ..).mpr (.inr (.inl mem)),h.symm⟩
    · exact ⟨e.key,mem,h.symm⟩
  · rintro ⟨k,mem,rfl⟩
    by_cases h : k ∈ keys
    · exact .inl ⟨h,rfl⟩
    · exact .inr ⟨mem,h,rfl⟩

/-- The closing record for an address follows its last actual post. Without one it
carries the loaded boot word at timestamp zero. -/
@[expose] def memoryEnd (image : ProgramImage) (activity : Activity) (k : Nat) : Event :=
  let last := (activity.posts.reverse.lookup k).getD ((image.initialMemory.readWord k).toNat,0)
  ⟨k,last.1,last.2⟩

private theorem final_events (image : ProgramImage) (activity : Activity) :
    let keys := image.loadedWordAddresses
    let inv := activity.inventory keys (fun k => (image.initialMemory.readWord k).toNat)
    inv.final = (activity.keys keys).map (memoryEnd image activity) := by
  dsimp only
  rw [← activity.final_keys image.loadedWordAddresses (fun k => (image.initialMemory.readWord k).toNat),List.map_map]
  symm
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro e mem
  have last := ((activity.final_membership ..).mp mem).2
  cases e with
  | mk k v t =>
    change (v,t) = _ at last
    simp only [Function.comp_apply,memoryEnd,← last,id_eq]

/-- Addresses with different opening and closing records. Clocks are part of the record
even when a guest writes back the original value. -/
@[expose] def changedMemoryKeys (image : ProgramImage) (activity : Activity) : List Nat :=
  (activity.keys image.loadedWordAddresses).filter fun k => memoryEnd image activity k != memoryOrigin image activity k

/-- An untouched loaded word contributes the same event on both sides, including BSS. -/
theorem untouched_not_mem_changed {image : ProgramImage} {activity : Activity} {k : Nat}
    (loaded : k ∈ image.loadedWordAddresses) (untouched : activity.posts.reverse.lookup k = none) :
    k ∉ changedMemoryKeys image activity := by
  simp [changedMemoryKeys,memoryOrigin,memoryEnd,loaded,untouched]

private theorem zip_stream {α β γ : Type} [DecidableEq γ] (f : α → List γ) (g : β → List γ)
    (xs : List α) (ys : List β) (size : xs.length = ys.length) :
    ((List.zipWith (fun x y => f x ++ g y) xs ys).flatten).Perm (xs.flatMap f ++ ys.flatMap g) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      have rest := ih ys (by simpa using size)
      apply List.perm_iff_count.mpr
      intro v
      have eq := rest.count_eq v
      simp only [List.zipWith_cons_cons, List.flatten_cons, List.flatMap_cons,List.count_append] at eq ⊢
      omega

private theorem split_streams (locals : List (List (Event × Event))) (chunks : List Rows) (inv : Inventory)
    (size : locals.length = chunks.length) (lanes : ∀ lane, chunks.flatMap (· lane) = inv.rows lane) :
    let traffic := List.zipWith ofMemory locals chunks
    (traffic.flatMap Interactions.received).Perm
      (locals.flatten.map (fun p => message .finalize p.1) ++ inv.final.map (message .finalize)) ∧
    (traffic.flatMap Interactions.sent).Perm
      (locals.flatten.map (fun p => message .finalize p.2) ++ inv.initial.map (message .init)) := by
  have collect (f : (Event × Event) → Message) (lane page : Lane) (encode : Event → Message) :
      let localPart := fun xs : List (Event × Event) => xs.map f
      let globalPart := fun r : Rows => (r lane).map encode ++ (r page).map (message page)
      ((List.zipWith (fun xs r => localPart xs ++ globalPart r) locals chunks).flatten).Perm
        (locals.flatten.map f ++ (inv.rows lane).map encode ++ (inv.rows page).map (message page)) := by
    dsimp only
    have split := zip_stream (fun xs : List (Event × Event) => xs.map f)
      (fun r : Rows => (r lane).map encode ++ (r page).map (message page)) locals chunks size
    have parts := List.flatMap_append_perm chunks (fun r : Rows => (r lane).map encode)
      (fun r => (r page).map (message page))
    rw [← lanes lane,← lanes page,List.map_flatMap,List.map_flatMap,List.append_assoc,List.map_flatten]
    apply split.trans
    apply List.Perm.append_left
    exact parts.symm
  constructor
  · have h := collect (fun p => message .finalize p.1) .finalize .pageFinalize (message .finalize)
    simpa only [List.flatMap_def,List.map_zipWith,ofMemory,List.append_assoc,Inventory.rows,List.map_nil,
      List.append_nil,Function.comp_def] using h
  · have h := collect (fun p => message .finalize p.2) .init .pageInit (message .init)
    simpa only [List.flatMap_def,List.map_zipWith,ofMemory,List.append_assoc,Inventory.rows,List.map_nil,
      List.append_nil,Function.comp_def] using h

private theorem cancel_unchanged (keys : List Nat) (first last : Nat → Event) (left right : List Message) :
    let changed := keys.filter fun k => last k != first k
    let encode := message .finalize
    (left ++ keys.map (encode ∘ last)).Perm (right ++ keys.map (encode ∘ first)) ↔
      (left ++ changed.map (encode ∘ last)).Perm (right ++ changed.map (encode ∘ first)) := by
  let differs := fun k => last k != first k
  have partition := List.filter_append_perm differs keys
  have same : ((keys.filter fun k => !differs k).map (message .finalize ∘ last)) =
      ((keys.filter fun k => !differs k).map (message .finalize ∘ first)) := by
    apply List.map_congr_left
    intro k mem
    have eq : last k = first k := by simpa [differs] using (List.mem_filter.mp mem).2
    rw [Function.comp_apply,Function.comp_apply,eq]
  have reorder (events : List Message) (f : Nat → Event) :=
    ((partition.map (message .finalize ∘ f)).append_left events)
  dsimp only
  have ending := reorder left last
  have start := reorder right first
  simp only [List.map_append, ← List.append_assoc] at ending start
  rw [same] at ending
  constructor
  · intro balance
    exact (List.perm_append_right_iff _).mp (ending.trans (balance.trans start.symm))
  · intro balance
    exact ending.symm.trans ((balance.append_right _).trans start)

/-- The remaining messages once equal boundary records have been canceled. -/
@[expose] def memoryEndpointsBalance (image : ProgramImage) (activity : Activity) (locals : List (List (Event × Event))) : Prop :=
  let changed := changedMemoryKeys image activity
  (locals.flatten.map (fun p => message .finalize p.1) ++ changed.map (message .finalize ∘ memoryEnd image activity)).Perm
    (locals.flatten.map (fun p => message .finalize p.2) ++ changed.map (message .finalize ∘ memoryOrigin image activity))

/-- Remove the setup and finalization messages of every unchanged address. The
remaining permutation compares the actual local endpoint messages across CPU shards
with the opening and closing events of the changed addresses. This works for
arbitrary placements that preserve the supervisor inventory. -/
theorem supervisor_message_balance_iff {file : ByteArray} {image : ProgramImage} (loaded : Elf.supervisor? file = some image)
    (activity : Activity) {locals : List (List (Event × Event))} {chunks : List Rows}
    (size : locals.length = chunks.length)
    (lanes : ∀ lane, chunks.flatMap (· lane) =
      (activity.inventory image.loadedWordAddresses (fun k => (image.initialMemory.readWord k).toNat)).rows lane) :
    let traffic := List.zipWith ofMemory locals chunks
    (traffic.flatMap Interactions.received).Perm (FormalModel.StockProgramSetup.messages image none ++
      traffic.flatMap Interactions.sent) ↔ memoryEndpointsBalance image activity locals := by
  let keys := image.loadedWordAddresses
  let inv := activity.inventory keys (fun k => (image.initialMemory.readWord k).toNat)
  have clocks : inv.initial.map (message .finalize) = inv.initial.map (message .init) := by
    apply List.map_congr_left
    intro e mem
    have zero := ((activity.initial_membership ..).mp mem).2.1
    simp only [message,zero]
  have origins := (memoryOrigins_perm loaded activity).map (message .finalize)
  rw [List.map_append,setupMemoryEvents_messages,clocks,List.map_map] at origins
  obtain ⟨received,sent⟩ := split_streams locals chunks inv size lanes
  have ends := final_events image activity
  rw [ends,List.map_map] at received
  let start := FormalModel.StockProgramSetup.messages image none
  let traffic := List.zipWith ofMemory locals chunks
  have sources : (start ++ traffic.flatMap Interactions.sent).Perm
      (locals.flatten.map (fun p => message .finalize p.2) ++
       (activity.keys keys).map (message .finalize ∘ memoryOrigin image activity)) := by
    apply List.perm_iff_count.mpr
    intro v
    have s := sent.count_eq v
    have o := origins.count_eq v
    simp only [List.count_append] at s o ⊢
    change start.count v + (inv.initial.map (message .init)).count v = _ at o
    change (traffic.flatMap Interactions.sent).count v = _ at s
    dsimp only [keys]
    omega
  have normalized := cancel_unchanged (activity.keys keys) (memoryOrigin image activity) (memoryEnd image activity)
    (locals.flatten.map (fun p => message .finalize p.1)) (locals.flatten.map (fun p => message .finalize p.2))
  exact ⟨fun h => normalized.mp (received.symm.trans (h.trans sources)),
    fun h => received.trans ((normalized.mpr h).trans sources.symm)⟩

private theorem handoff_shift {α : Type*} {first last : α} {edges : List (α × α)}
    (chain : LookupAccessList.IsHandoffChain first edges last) :
    edges.map Prod.fst ++ [last] = first :: edges.map Prod.snd := by
  induction edges generalizing first with
  | nil => exact congrArg (fun x => [x]) (show first = last from chain).symm
  | cons edge rest ih =>
    simp only [List.map_cons,List.cons_append,ih chain.2,chain.1]

/-- The ordinary per-address memory handoff condition suffices for the supervisor
Global ledger. Each shard contributes its first and last complete event at an address.
Grouping preserves repeated occurrences before projecting them to hash inputs. -/
theorem memoryEndpointsBalance_of_handoffs (image : ProgramImage) (activity : Activity)
    (locals : List (List (Event × Event)))
    (covered : ∀ edge ∈ locals.flatten, edge.1.key ∈ activity.keys image.loadedWordAddresses)
    (chains : ∀ k ∈ activity.keys image.loadedWordAddresses, LookupAccessList.IsHandoffChain
      (memoryOrigin image activity k) (locals.flatten.filter fun edge => decide (edge.1.key = k)) (memoryEnd image activity k)) :
    memoryEndpointsBalance image activity locals := by
  let keys := activity.keys image.loadedWordAddresses
  let edges := fun k => locals.flatten.filter (fun e => decide (e.1.key = k))
  let first := memoryOrigin image activity
  let last := memoryEnd image activity
  have grouped : (keys.flatMap edges).Perm locals.flatten :=
    List.flatMap_filter_key_perm keys locals.flatten
      (fun e => e.1.key) (activity.keys_nodup _) covered
  have one (k : Nat) (hk : k ∈ keys) :
      ((edges k).map Prod.fst ++ [last k]).Perm ((edges k).map Prod.snd ++ [first k]) := by
    rw [handoff_shift (chains k hk)]
    exact List.perm_append_comm (l₁ := [first k]) (l₂ := (edges k).map Prod.snd)
  have sides (endpoint : Event × Event → Event) (boundary : Nat → Event) :
      (locals.flatten.map endpoint ++ keys.map boundary).Perm
        (keys.flatMap (fun k => (edges k).map endpoint ++ [boundary k])) := by
    have groupedSide := (grouped.map endpoint).symm.append_right (keys.map boundary)
    rw [List.map_flatMap] at groupedSide
    apply groupedSide.trans
    simpa only [← List.map_eq_flatMap] using
      List.flatMap_append_perm keys (fun k => (edges k).map endpoint) (fun k => [boundary k])
  have raw := (sides Prod.fst last).trans ((List.Perm.flatMap_left keys one).trans (sides Prod.snd first).symm)
  apply (cancel_unchanged keys first last _ _).mp
  simpa only [List.map_append,List.map_map,Function.comp_def] using raw.map (message .finalize)

/-- Per-address physical occurrence counts, before hashing. Every local read has one
post at the same address; setup and the worker's initializers supply one opening
at each address with a finalizer. No word or clock handoff premise is used. -/
theorem memoryAddressOccurrences {file : ByteArray} {image : ProgramImage} (loaded : Elf.supervisor? file = some image)
    (activity : Activity) {inputs : List LocalMemoryInput} {locals : List (List (Event × Event))}
    (history : LocalMemoryHistory inputs locals) (chunks : List Rows)
    (lanes : ∀ lane, chunks.flatMap (· lane) =
      (activity.inventory image.loadedWordAddresses (fun k => (image.initialMemory.readWord k).toNat)).rows lane) :
    (locals.flatten.map (fun p => p.1.key) ++ (chunks.flatMap (· .finalize)).map Event.key).Perm
      (image.loadedWordMap.map Prod.fst ++ locals.flatten.map (fun p => p.2.key) ++ (chunks.flatMap (· .init)).map Event.key) := by
  have same : locals.flatten.map (fun p => p.1.key) = locals.flatten.map (fun p => p.2.key) := by
    apply List.map_congr_left
    intro p hp
    obtain ⟨r,mem,hp⟩ := List.mem_flatten.mp hp
    exact history.aligned r mem p hp
  have grouped := (memoryOrigins_perm loaded activity).map Event.key
  simp only [List.map_append,List.map_map,Function.comp_def,setupMemoryEvents,memoryOrigin] at grouped
  simp only [List.map_id'] at grouped
  change (image.loadedWordMap.map Prod.fst ++ (activity.inventory _ _).initial.map Event.key).Perm (activity.keys _) at grouped
  rw [same,lanes .init,lanes .finalize]
  change (_ ++ (activity.inventory _ _).final.map Event.key).Perm (_ ++ _ ++ (activity.inventory _ _).initial.map Event.key)
  rw [activity.final_keys]
  apply List.perm_iff_count.mpr
  intro k
  have paired := grouped.count_eq k
  simp only [List.count_append] at paired ⊢
  omega

end SP1Clean.Export.NativeShard.SpatialReads.Payload
