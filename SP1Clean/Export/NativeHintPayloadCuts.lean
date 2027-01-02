module

public import SP1Clean.Export.BoundaryPayloadHostHeaders
import SP1Clean.Export.NativeHintWordCharges
public import SP1Clean.Export.NativeHostPayloadCuts

/-! # The unpadded HINT payload charged before each CPU cut

The signed headers come from every enabled physical HINT_READ. Their clock and length
permutation identifies the items removed by the corresponding prefix of the CPU tape.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore HostHintReadCPU HostHintReadLocal BoundaryPayload
open NativeShard.SpatialReads.Payload
attribute [local irreducible] WriteSourceRegistry.withSources preprocessing assembly SnapshotMemoryEnsemble.inventory
  OrderedMemoryEnsemble.Inventory.views HostLocalCore.tables LocalCore.tables

private theorem mask_take {A : Type*} (early : A → Prop) [DecidablePred early] (charge : A → ℤ)
    (xs : List A) (n : ℕ) (ranked : ∀ i (h : i < xs.length), early xs[i] ↔ i < n) :
    (xs.map fun x => if early x then charge x else 0).sum = ((xs.take n).map charge).sum := by
  induction xs generalizing n with
  | nil => simp
  | cons head tail ih =>
    have first := ranked 0 (by simp)
    cases n with
    | zero =>
      have later (x) (m : x ∈ head :: tail) : ¬ early x := by
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
        exact fun h => Nat.not_lt_zero _ ((ranked i hi).mp h)
      simp only [List.take_zero,List.map_nil,List.sum_nil]
      apply List.sum_eq_zero
      rintro _ mem
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
      exact ite_eq_right (later x m)
    | succ n =>
      have yes : early head := first.mpr (Nat.zero_lt_succ n)
      have next (i) (hi : i < tail.length) : early tail[i] ↔ i < n := by
        have atNext := ranked (i+1) (Nat.succ_lt_succ hi)
        change early tail[i] ↔ i+1 < n+1 at atNext
        exact atNext.trans Nat.add_lt_add_iff_right
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons,ite_eq_left yes,ih n next]

private def stampedDebit (cut : ℕ) (r : ℕ × ℕ) : ℤ := if r.1 < cut then 8 + (r.2 : ℤ) else 0

private theorem neg_sum {A : Type*} (f : A → ℤ) (xs : List A) :
    (xs.map fun x => -f x).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,add_comm]

private theorem filter_debits {A : Type*} (time : A → ℕ) (length : A → Option ℕ) (clock : ℕ) (rows : List A) :
    ((rows.filterMap fun row => (length row).map (fun n => (time row,n))).map (stampedDebit clock)).sum =
      (rows.map fun row => if time row < clock then ((length row).map (fun (n : ℕ) => 8 + (n : ℤ))).getD 0 else 0).sum := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    cases len : length r <;> simp [len,stampedDebit,ih]

private theorem signed_hint (cut : ℕ) (r : HostHintReadChip.Inputs SP1Field) (live : HostHintReadChip.Spec r) :
    hostBefore cut (HostSources.hint r) =
      -stampedDebit cut (clkNat r.call.clk_high r.call.clk_low,Word.toNat r.call.arg2) := by
  rw [hint_header_before cut live]
  unfold stampedDebit
  split_ifs <;> simp

/-- The physical HINT headers' signed debits at this clock equal the complete queue items
consumed by the chronological CPU prefix. -/
theorem hint_payload_cut {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (paid : ExternalSourcesOpen w)
    (c : GroundingCarrier (cpuBoundary w)) (n : ℕ) :
    let t := handlerTable (nativeHost w)
    ((HostHintReadCoverage.activeEnvs t t.data).map fun env =>
      hostBefore (c.timeline.start n) (HostSources.hint (HostHintReadCoverage.input env))).sum =
        - ((c.events.take n).map hintDebit).sum := by
  intro t
  obtain ⟨store,stored⟩ := native_persistent_queue w checked fit paid
  have tSpec := native_host_queue_specs checked fit paid stored (handlerTable (nativeHost w)) (List.mem_cons_self ..)
  let cut := c.timeline.start n
  let rows := HostHintReadCoverage.activeEnvs t t.data
  let stamp (env : Environment SP1Field) := let call := (HostHintReadCoverage.input env).call
    (clkNat call.clk_high call.clk_low,Word.toNat call.arg2)
  have one (env) (m : env ∈ rows) : hostBefore cut (HostSources.hint (HostHintReadCoverage.input env)) =
      -stampedDebit cut (stamp env) := by
    have on := of_decide_eq_true (List.mem_filter.mp m).2
    obtain ⟨row,here,rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
    have valid := tSpec row here
    rw [handlerTable_component] at valid
    have live := HostHintReadCoverage.active_spec _ valid on
    exact signed_hint cut _ live
  have physical := (native_hint_stamps checked fit paid c).map (stampedDebit cut)
  have cpu (i : ℕ) (hi : i < c.ordered.length) :
      StateMsg.timeNat (c.ordered[i].edge (nativeHost w).data).1 < cut ↔ i < n := by
    rw [(c.ordered[i]).edge_setData (nativeHost w).data (cpuBoundary w).data,native_carrier_clock c ⟨i,hi⟩]
    exact ⟨fun h => by
      by_contra! late
      exact (Nat.not_lt_of_ge (c.timeline.strictMono_start.monotone late)) h,c.timeline.strictMono_start⟩
  have chronological := mask_take (fun r : ExecutionRow SP1Prime => StateMsg.timeNat (r.edge (nativeHost w).data).1 < cut)
    (fun (r : ExecutionRow SP1Prime) => hintDebit r.event) c.ordered n cpu
  have charges := (filter_debits (fun r : ExecutionRow SP1Prime => StateMsg.timeNat (r.edge (nativeHost w).data).1)
    (fun r => HintReadDemand.length? r.event) cut c.ordered).trans chronological
  have sum : (rows.map fun e => stampedDebit cut (stamp e)).sum =
      ((c.events.take n).map hintDebit).sum := by
    unfold rows stamp
    simpa only [List.map_map,Function.comp_def,ExecutionCarrier.events,← List.map_take] using physical.sum_eq.symm.trans charges
  change (rows.map _).sum = _
  rw [List.map_congr_left one,neg_sum (fun e => stampedDebit cut (stamp e)) rows,sum]

end SP1Clean.Export.WriteObservationAssembly
