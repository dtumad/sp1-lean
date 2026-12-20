module

public import SP1Clean.Export.NativeReadCharges
public import SP1Clean.Proofs.Operations.CumulativeBudget

/-! # Native read accumulation fits a nonwrapping three-limb counter

Authentic dispatch lengths equal the sum of selected lanes across the complete placement
inventory. Every placement covers at most eight lanes and costs two raw position occurrences.
This derives the representation width from the physical verifier even at arbitrary public limits.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Machine Semantics Soundness WriteSourceRegistry WriteEffects WriteAllocation

variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

private theorem sum_advances {α : Type*} (rows : List α) (prev next amount : α → ℕ)
    (step : ∀ r ∈ rows, next r = prev r + amount r) :
    (rows.map next).sum = (rows.map prev).sum + (rows.map amount).sum := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,step r List.mem_cons_self,ih (fun x m => step x (List.mem_cons_of_mem _ m))]
    omega

private theorem sum_le_rows {α : Type*} (rows : List α) (weight : α → ℕ) (k : ℕ)
    (perRow : ∀ r ∈ rows, weight r ≤ k) : (rows.map weight).sum ≤ k * rows.length := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have one := perRow r List.mem_cons_self
    have rest := ih (fun x m => perRow x (List.mem_cons_of_mem _ m))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

/-- All authentic byte requests are accounted for by the physical group lane counts.
An active group cannot discharge more than eight requested bytes. -/
theorem readBytes_placement (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w) :
    let gs := placementSteps (observed w)
    physicalReadBytes w = (gs.map fun g => g.plan.size.val).sum ∧ physicalReadBytes w ≤ 8 * gs.length := by
  let seen := observed w
  let ds := physicalDispatches seen
  let gs := placementSteps seen
  let pos (p : Placement SP1Field) := Address.toNat p.position
  have dsStep (d : Dispatch SP1Field) (m : d ∈ ds) :
      pos (d.finish d.flags) = pos (d.start d.flags) + d.request.header.length.toNat := by
    have valid := (physical_dispatch_valid w checked fit raw.effects d m).1
    have same := valid.guest_length
    obtain ⟨_,_,size,base,_,_,_,_,_,_,finish,_⟩ := valid
    have endPos := finish.2.2.2
    change Address.toNat d.endPosition = Address.toNat d.basePosition + Address.toNat d.payloadLength at endPos
    rwa [base,size,← same] at endPos
  have gsStep (g : WriteEffects.Group SP1Field) (m : g ∈ gs) : pos g.next = pos g.previous + g.plan.size.val ∧ g.plan.size.val ≤ 8 := by
    obtain ⟨present,on⟩ := placement_step_active seen ((observed_constraints w).mp checked) g m
    obtain ⟨valid,f,s,o,_,room,_,plan⟩ := native_group_plan w checked fit raw.effects g present
    obtain ⟨_,sampled,_,key,_,_⟩ := native_guest_octets w checked fit raw.effects g present
    have move := Group.movements valid (key ▸ sampled.1) plan room on
    exact ⟨move.position,by have := move.fits; omega⟩
  have positionSum := ((native_placement_inventory w checked fit raw.effects).map pos).sum_eq
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def] at positionSum
  change _ + (gs.map fun g => pos g.next).sum = (ds.map fun d => pos (d.finish d.flags)).sum + _ at positionSum
  rw [sum_advances ds _ _ _ dsStep,sum_advances gs _ _ _ (fun g m => (gsStep g m).1)] at positionSum
  change (ds.map fun d => pos (d.start d.flags)).sum + _ = _ + (gs.map fun g => pos g.previous).sum at positionSum
  have exactSum : physicalReadBytes w = (gs.map fun g => g.plan.size.val).sum := by
    change (ds.map fun d => d.request.header.length.toNat).sum = _
    omega
  exact ⟨exactSum,exactSum ▸ sum_le_rows gs _ 8 (fun g m => (gsStep g m).2)⟩

/-- Total read work is strictly below four field characteristics and fits 48 bits.
A raw scalar field sum alone would discard the upper part of this physical range. -/
theorem physicalReadBytes_capacity (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w) :
    physicalReadBytes w < 4 * SP1Prime ∧ physicalReadBytes w < 2^48 := by
  have rows := placement_count_lt w fit
  have bytes := (readBytes_placement checked fit raw).2
  unfold SP1Prime at *
  omega

/-- The shared accumulator ledgers admit exactly the allowed totals for this observer's
actual physical byte charges. The placement inventory supplies their representation bound. -/
theorem readAccounts_iff (limit : ℕ) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w) :
    (∃ rows terminal, CumulativeBudget.Accounts (p := SP1Prime) limit
      ((physicalDispatches (observed w)).map fun d => d.request.header.length.toNat) rows terminal) ↔ physicalReadBytes w ≤ limit :=
  CumulativeBudget.accounts_iff _ _ (physicalReadBytes_capacity checked fit raw).2

end SP1Clean.Export.WriteObservationAssembly
