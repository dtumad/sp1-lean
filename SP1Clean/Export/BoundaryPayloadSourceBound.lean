module

import SP1Clean.Export.BoundaryPayloadInteriorBalance
public import SP1Clean.Export.BoundaryPayloadPublisherLedgers
public import SP1Clean.Export.BoundaryPayloadReceiptMeaning

/-! # Binding the complete signed peak check to the original RAM and host records

All six actual verifier balances are used on a single physical witness. The two
source permutations transport the signed cutoff sum from the checked receivers
to the original 125-table trace.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat BoundaryPayload
attribute [local instance 2000] FiniteField.instDecidableEq
variable (ctx : InstalledAssembly.Context)

private theorem registered (ch : RawChannel SP1Field) (member : ch ∈ channels) : ch ∈ (assembly ctx).channels :=
  List.mem_append_left _ member

attribute [local irreducible] HintPeaks.assembly marked assembly

private theorem separated (ch : RawChannel SP1Field) (ram : ch.name ≠ "sp1.native.boundary_payload_ram")
    (host : ch.name ≠ "sp1.native.boundary_payload_host") : ch ≠ ramChannel.toRaw ∧ ch ≠ headerChannel.toRaw :=
  ⟨fun h => ram (congrArg RawChannel.name h),fun h => host (congrArg RawChannel.name h)⟩

private theorem map_values {R : Type*} (xs : List R) (f g : R → ℤ) (same : ∀ r ∈ xs, f r = g r) :
    (xs.map f).sum = (xs.map g).sum := congrArg List.sum (List.map_congr_left same)

/-- The original signed payload at each natural cutoff is at most the installed ceiling. The
source-bit facts are precisely the local gate theorems of the two projecting registries. -/
theorem source_bound (w : EnsembleWitness (assembly ctx)) (checked : w.Constraints) (fit : w.InteractionsFit .logUp)
    (raw : w.Balanced .logUp)
    (ramBits : ∀ f x, x ∈ ramOccurrences ctx (project ctx w) f → IsBool x.1)
    (hostBits : ∀ f x, x ∈ hostOccurrences ctx (project ctx w) f → IsBool x.1) (cut : ℕ) :
    (ctx.source.resources .boundaryBytes : ℤ) + ((ramRecords ctx (project ctx w)).map (ramBefore cut)).sum +
      ((hostRecords ctx (project ctx w)).map (hostBefore cut)).sum ≤ ctx.limits.boundaryBytes := by
  classical
  let limit := ctx.limits.boundaryBytes
  let initial := ctx.source.resources .boundaryBytes
  let final := ctx.target.resources .boundaryBytes
  let markedW := (appended ctx).project w
  let priorW := project ctx w
  obtain ⟨rs,good,read⟩ := suffix_rows ctx w checked
  have paid (ch : RawChannel SP1Field) (mem : ch ∈ channels) : BalancedInteractions (w.interactionsWith ch) :=
    EnsembleWitness.balancedChannels_of_balanced fit raw ch (registered ctx ch mem)
  have internal (ch : RawChannel SP1Field) (mem : ch ∈ channels) (private_ : ch ≠ ramChannel.toRaw ∧ ch ≠ headerChannel.toRaw) :
      BalancedInteractions (rs.ledger initial final ch) := by
    have all := paid ch mem
    rw [internal_ledger ctx w ch mem private_,read] at all
    exact all
  have sources (ch : RawChannel SP1Field) (mem : ch ∈ channels) :
      BalancedInteractions (markedW.interactionsWith ch ++ rs.ledger initial final ch) := by
    have all := paid ch mem
    rw [(appended ctx).ledger,read] at all
    exact all
  have ram := sources ramChannel.toRaw List.mem_cons_self
  rw [ram_published,rs.ram_ledger] at ram
  let allRam := ramFamilies.flatMap (ramOccurrences ctx priorW)
  have rb (r) (m : r ∈ allRam) : IsBool r.1 := by
    obtain ⟨f,_,member⟩ := List.mem_flatMap.mp m
    exact ramBits f r member
  have ramPerm := ramChannel.gated_perm_of_balanced allRam Prod.fst Prod.snd rs.ram (fun r => r.1.active) (fun r => r.1.transfer)
    rb (fun r m => (good.ram r m).1) ram
  have host := sources headerChannel.toRaw (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [host_published,rs.host_ledger] at host
  let allHost := hostFamilies.flatMap (hostOccurrences ctx priorW)
  have hb (r) (m : r ∈ allHost) : IsBool r.1 := by
    obtain ⟨f,_,member⟩ := List.mem_flatMap.mp m
    exact hostBits f r member
  have hostPerm := headerChannel.gated_perm_of_balanced allHost Prod.fst Prod.snd rs.host Host.active Host.header
    hb (fun r m => (good.host r m).1) host
  have bounded := rs.receipt_bound limit initial final cut good
    (internal _ (by simp [channels]) (separated _ (by decide) (by decide)))
    (internal _ (by simp [channels]) (separated _ (by decide) (by decide)))
    (internal _ (by simp [channels]) (separated _ (by decide) (by decide)))
    (internal _ (by simp [channels]) (separated _ (by decide) (by decide)))
  let ramRows := live rs.ram (fun r => r.1.active)
  let hostRows := live rs.host Host.active
  have ramMeaning := map_values ramRows (fun r => r.2.beforeCut cut) (fun r => ramBefore cut r.1.transfer) (by
    intro r m
    obtain ⟨_,clock,_,_,output⟩ := good.ram r (List.mem_filter.mp m).1
    rw [output]; exact ram_before cut r.1 clock)
  have hostMeaning := map_values hostRows (fun r => r.receipt.beforeCut cut) (fun r => hostBefore cut r.header) (by
    intro r m
    exact host_before cut r (good.host r (List.mem_filter.mp m).1))
  have ramEq := (ramPerm.map (ramBefore cut)).sum_eq
  have hostEq := (hostPerm.map (hostBefore cut)).sum_eq
  have ramList : ramRecords ctx priorW = (allRam.filter (fun r => decide (r.1 = 1))).map Prod.snd := by
    apply congrArg (List.map Prod.snd)
    exact List.filter_congr fun r _ => Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq])
  have hostList : hostRecords ctx priorW = (allHost.filter (fun r => decide (r.1 = 1))).map Prod.snd := by
    apply congrArg (List.map Prod.snd)
    exact List.filter_congr fun r _ => Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq])
  rw [← ramList] at ramEq
  rw [← hostList] at hostEq
  change ((ramRecords ctx priorW).map (ramBefore cut)).sum = ((ramRows.map (fun r => r.1.transfer)).map _).sum at ramEq
  change ((hostRecords ctx priorW).map (hostBefore cut)).sum = ((hostRows.map Host.header).map _).sum at hostEq
  change (initial : ℤ) + ((ramRows.map Prod.snd ++ hostRows.map Host.receipt).map (Contribution.beforeCut cut)).sum ≤ limit at bounded
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,ramMeaning,hostMeaning] at bounded
  simp only [List.map_map,Function.comp_def] at ramEq hostEq
  change (initial : ℤ) + _ + _ ≤ limit
  rw [ramEq,hostEq,add_assoc]
  exact bounded

end SP1Clean.Export.NativeShard.SpatialReads.Payload
