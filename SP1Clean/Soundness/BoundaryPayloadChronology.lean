module

public import SP1Clean.Math.SP1Field
public import SP1Clean.Native.Operations.BoundaryPayloadClock
public import SP1ToMathlib.RankedGrounding

/-! # Payload at every cut of the signed retirement history

The cursor ledger forces one exhaustive walk through the live retirement rows.
For any natural cutoff we add the signed work of exactly the retirements strictly
before that clock. The result is bounded even when no receipt occurs at the cutoff.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit Multiset.RankedGrounding

/-- The two private cut messages emitted by the original physical retirement row. -/
@[expose] def Retirement.edge (r : Retirement SP1Field) : Cut SP1Field × Cut SP1Field :=
  ((r.previousRank,r.change.amounts.before),(r.nextRank,r.change.amounts.after))

/-- Signed work of this complete retirement when it has already occurred. -/
@[expose] def Retirement.beforeCut (cut : ℕ) (r : Retirement SP1Field) : ℤ :=
  if Address.toNat r.clock < cut then
    (Address.toNat r.change.amounts.produced : ℤ) - Address.toNat r.change.amounts.consumed
  else 0

/-- A live destination rank is exactly one above the authentic retirement clock. -/
theorem Retirement.next_rank {r : Retirement SP1Field} {limit : ℕ} (valid : r.Valid limit) (live : r.active = 1) :
    Address.toNat r.nextRank = Address.toNat r.clock + 1 := by
  have advance := valid.2.1.2.2.2
  change Address.toNat r.nextRank = Address.toNat r.clock + Address.toNat #v[r.active,0,0] at advance
  rwa [live,show Address.toNat (#v[1,0,0] : fields 3 SP1Field) = 1 by decide] at advance

attribute [local irreducible] Address.toNat

private theorem sum_before {E V : Type*} (edge : E → V × V) (rank : V → ℕ)
    (time : E → ℕ) (work : E → ℤ) (cut : ℕ) {path : List E} {start finish : V}
    (walk : Multiset.Walk.IsWalk edge start finish path)
    (ordered : ∀ r ∈ path, rank (edge r).1 ≤ time r ∧ time r < rank (edge r).2)
    (late : cut ≤ rank start) : (path.map (fun r => if time r < cut then work r else 0)).sum = 0 := by
  induction path generalizing start with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨rfl,tail⟩ := walk
    obtain ⟨prior,post⟩ := ordered r (List.mem_cons_self ..)
    have rest := ih tail (fun s m => ordered s (List.mem_cons_of_mem _ m)) (by omega)
    simp only [List.map_cons,List.sum_cons,ite_eq_right (by omega : ¬ time r < cut),rest,add_zero]

private theorem bounded_walk {E V : Type*} (edge : E → V × V) (rank : V → ℕ) (value : V → ℤ)
    (time : E → ℕ) (work : E → ℤ) (cut : ℕ) (limit : ℤ) {path : List E} {start finish : V}
    (walk : Multiset.Walk.IsWalk edge start finish path)
    (ordered : ∀ r ∈ path, rank (edge r).1 ≤ time r ∧ time r < rank (edge r).2)
    (steps : ∀ r ∈ path, value (edge r).2 - value (edge r).1 = work r ∧ value (edge r).2 ≤ limit)
    (bounded : value start ≤ limit) :
    value start + (path.map (fun r => if time r < cut then work r else 0)).sum ≤ limit := by
  induction path generalizing start with
  | nil => simpa using bounded
  | cons r rest ih =>
    obtain ⟨rfl,tail⟩ := walk
    have remaining := fun s m => ordered s (List.mem_cons_of_mem r m)
    obtain ⟨prior,post⟩ := ordered r (List.mem_cons_self ..)
    obtain ⟨accounted,horizon⟩ := steps r (List.mem_cons_self ..)
    simp only [List.map_cons,List.sum_cons]
    split_ifs with done
    · have h := ih tail remaining (fun s m => steps s (List.mem_cons_of_mem r m)) horizon
      omega
    · have h := sum_before edge rank time work cut tail remaining (by omega)
      rw [h,add_zero,add_zero]
      exact bounded

/-- Physical endpoint balance and local checks imply the peak bound at every clock,
including gaps, empty shards, and cuts inside runs of zero-change retirements. -/
theorem payload_before_cut (cut limit : ℕ) (rows : List (Retirement SP1Field)) (start finish : Cut SP1Field)
    (checked : ∀ r ∈ rows, r.Valid limit ∧ r.active = 1)
    (balanced : EndpointBalanced (↑rows) Retirement.edge start finish)
    (initial : Address.toNat start.2 ≤ limit) :
    (Address.toNat start.2 : ℤ) + (rows.map (Retirement.beforeCut cut)).sum ≤ limit := by
  classical
  obtain ⟨path,walk,exhausts⟩ := exists_exhaustiveTrail_of_endpointBalanced (↑rows) Retirement.edge
    (fun c => Address.toNat c.1) start finish balanced (by
      intro r member
      obtain ⟨valid,live⟩ := checked r member
      have rank := Retirement.next_rank valid live
      have ordered := valid.2.2.2.1
      change Address.toNat r.previousRank < Address.toNat r.nextRank
      omega)
  have perm := Multiset.coe_eq_coe.mp exhausts
  rw [← (perm.map (Retirement.beforeCut cut)).sum_eq]
  apply bounded_walk Retirement.edge (fun x => Address.toNat x.1) (fun x => (Address.toNat x.2 : ℤ))
    (fun r => Address.toNat r.clock)
    (fun r => (Address.toNat r.change.amounts.produced : ℤ) - Address.toNat r.change.amounts.consumed) cut limit walk
  · intro r member
    obtain ⟨valid,live⟩ := checked r (perm.mem_iff.mp member)
    refine ⟨valid.2.2.2.1,?_⟩
    change Address.toNat r.clock < Address.toNat r.nextRank
    rw [Retirement.next_rank valid live]
    omega
  · intro r member
    have good := (checked r (perm.mem_iff.mp member)).1.2.2.2.2
    exact ⟨good.step.trans good.delta.symm,Int.ofNat_le.mpr good.within⟩
  · exact Int.ofNat_le.mpr initial

end SP1Clean.BoundaryPayload
