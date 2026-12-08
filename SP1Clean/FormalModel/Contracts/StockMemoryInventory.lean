import SP1Clean.FormalModel.Contracts.StockMemoryLedger
import Std.Data.TreeSet.Lemmas
import Std.Data.TreeMap.Lemmas

/-! # The released prover's global memory inventory

The global worker unions the per-shard access bitmap, occupied hint chunks and all words
in the loaded program. Touched registers use their own zero initializers. MemoryProgram
accounts for loaded words, including explicitly loaded zero words. Hints use the last
occupied chunk at each destination. All streams here retain original retirement order.
-/

namespace SP1Clean.FormalModel.StockMemoryLedger

/-- Chronological inputs to the worker. An aligned hint's trailing padding is a write
but does not by itself add a key to the worker's bitmap. -/
structure Activity where
  /-- Register and aligned RAM addresses from ordinary and ECALL access roles. -/
  touched : List Nat
  /-- Nonempty eight-byte chunks of the hint payloads, in execution order. -/
  hints : List (Nat × Nat)
  /-- Every posted word, including padded hint writes. Payload is (value, released clock). -/
  posts : List (Nat × (Nat × Nat))

/-- Sorted global events, before allocation to any physical shard. -/
structure Inventory where
  /-- Initializers outside the loaded image, including the touched registers. -/
  initial : List Event
  /-- One final value and released timestamp per required key. -/
  final : List Event
  deriving DecidableEq, Repr

private def indexWrites {α : Type} (xs : List (Nat × α)) (start : Std.TreeMap Nat α := ∅) :=
  xs.foldl (fun m x => m.insert x.1 x.2) start

private theorem indexWrites_get {α : Type} (xs : List (Nat × α)) (key : Nat) (start : Std.TreeMap Nat α) :
    (indexWrites xs start)[key]? = (xs.reverse.lookup key).or start[key]? := by
  induction xs generalizing start with
  | nil => simp [indexWrites]
  | cons x xs ih =>
    obtain ⟨j,v⟩ := x
    rw [show indexWrites ((j,v) :: xs) start = indexWrites xs (start.insert j v) from rfl, ih]
    simp only [List.reverse_cons, List.lookup_append, Std.TreeMap.getElem?_insert]
    cases xs.reverse.lookup key <;> by_cases same : j = key <;> simp [List.lookup_cons, same]
    grind

/-- Ordered, duplicate-free union of CPU, loaded-image and occupied hint addresses. -/
def Activity.keys (a : Activity) (loaded : List Nat) : List Nat :=
  (Std.TreeSet.ofList (a.touched ++ loaded ++ a.hints.map Prod.fst)).toList

theorem Activity.mem_keys (a : Activity) (loaded : List Nat) (key : Nat) :
    key ∈ a.keys loaded ↔ key ∈ a.touched ∨ key ∈ loaded ∨ ∃ v, (key,v) ∈ a.hints := by
  simp [keys]

theorem Activity.keys_nodup (a : Activity) (loaded : List Nat) : (a.keys loaded).Nodup := by
  let t : Std.TreeSet Nat := .ofList (a.touched ++ loaded ++ a.hints.map Prod.fst)
  change List.Pairwise (· ≠ ·) t.toList
  exact t.distinct_toList.imp (fun {i j} h (eq : i = j) => h (by simp [eq]))

/-- Compute the worker's two streams. A register overrides a colliding bitmap entry.
Untouched loaded words retain their initial value and have clock zero. -/
def Activity.inventory (a : Activity) (loaded : List Nat) (initialWord : Nat → Nat) : Inventory :=
  let keys := a.keys loaded
  let image := Std.TreeSet.ofList loaded
  let touched := Std.TreeSet.ofList a.touched
  let hints := indexWrites a.hints
  let posts := indexWrites a.posts
  let register := fun key => decide (key < 32) && touched.contains key
  let initial := keys.filterMap fun key =>
    if register key then some ⟨key, 0, 0⟩
    else if image.contains key then none else some ⟨key, hints[key]?.getD 0, 0⟩
  let final := keys.map fun key => match posts[key]? with
    | none => ⟨key, initialWord key, 0⟩
    | some (value, clock) => ⟨key, value, clock⟩
  ⟨initial, final⟩

/-- The initializer comes from the most recent occupied hint chunk, or zero at a
fresh address. The loaded image and the touched-register rule decide its presence. -/
theorem Activity.initial_membership (a : Activity) (loaded : List Nat) (initialWord : Nat → Nat) (e : Event) :
    e ∈ (a.inventory loaded initialWord).initial ↔ e.key ∈ a.keys loaded ∧ e.clock = 0 ∧
      (if e.key < 32 ∧ e.key ∈ a.touched then e.value = 0
       else e.key ∉ loaded ∧ e.value = (a.hints.reverse.lookup e.key).getD 0) := by
  cases e with
  | mk k v t =>
    simp only [inventory, List.mem_filterMap, Std.TreeSet.contains_ofList, indexWrites_get,
      Std.TreeMap.getElem?_emptyc, Option.or_none]
    constructor
    · rintro ⟨j,mem,h⟩
      split at h
      next reg => cases h; simp_all
      next reg =>
        split at h
        next => contradiction
        next missing => cases h; simp_all
    · rintro ⟨mem,rfl,rule⟩
      refine ⟨k,mem,?_⟩
      by_cases reg : k < 32 ∧ k ∈ a.touched
      · have zero : v = 0 := by simpa [reg] using rule
        simp [reg,zero]
      · have pair : k ∉ loaded ∧ v = (a.hints.reverse.lookup k).getD 0 := by simpa [reg] using rule
        simp [reg,pair.1,pair.2]

/-- Initializer addresses are a subsequence of the same ordered, duplicate-free bitmap. -/
theorem Activity.initial_keys (a : Activity) (loaded : List Nat) (initialWord : Nat → Nat) :
    ((a.inventory loaded initialWord).initial.map Event.key) =
      (a.keys loaded).filter (fun k => decide ((k < 32 ∧ k ∈ a.touched) ∨ k ∉ loaded)) := by
  simp only [inventory, Std.TreeSet.contains_ofList, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
  generalize a.keys loaded = keys
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    by_cases reg : k < 32 ∧ k ∈ a.touched <;> by_cases image : k ∈ loaded <;>
      simp [reg,image,ih]

/-- Exactly one finalizer for each required key, independent of values and timestamps. -/
theorem Activity.final_keys (a : Activity) (loaded : List Nat) (initialWord : Nat → Nat) :
    ((a.inventory loaded initialWord).final.map Event.key) = a.keys loaded := by
  simp only [inventory, List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro k _
  simp only [Function.comp_apply]
  split <;> rfl

/-- Final values and clocks use the last write at that address or the original loaded word. -/
theorem Activity.final_membership (a : Activity) (loaded : List Nat) (initialWord : Nat → Nat) (e : Event) :
    e ∈ (a.inventory loaded initialWord).final ↔ e.key ∈ a.keys loaded ∧
      (e.value, e.clock) = (a.posts.reverse.lookup e.key).getD (initialWord e.key, 0) := by
  cases e with
  | mk k v t =>
    simp only [inventory, List.mem_map, indexWrites_get, Std.TreeMap.getElem?_emptyc, Option.or_none]
    constructor
    · rintro ⟨j,mem,h⟩
      cases found : a.posts.reverse.lookup j with
      | none => simp only [found] at h; cases h; exact ⟨mem, by rw [found]; rfl⟩
      | some vc => obtain ⟨value,clock⟩ := vc; simp only [found] at h; cases h; exact ⟨mem,by rw [found]; rfl⟩
    · rintro ⟨mem,eq⟩
      refine ⟨k,mem,?_⟩
      split <;> simp_all

end SP1Clean.FormalModel.StockMemoryLedger
