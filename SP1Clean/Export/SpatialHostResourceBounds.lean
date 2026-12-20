module

public import SP1Clean.Export.SpatialHostChargeSources
import SP1Clean.Proofs.Operations.CumulativeKeyedFunding

/-! # Both host resource ceilings on arbitrary spatial witnesses

The public terminal bounds apply to the charge sums of the two physical source tables.
The total running state is keyed, so padding, repeated amounts and arbitrary order of
the shared additions are all covered by the same signed accounting argument.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources
open Circuit Air.Flat CumulativeBudget
attribute [local instance 2000] FiniteField.instDecidableEq
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] withEventCounter SpatialReads.assembly NativeShard.assembly
  hintWork

/-- The two physical sources have disjoint resource keys on every row, including padding. -/
theorem keys (w : EnsembleWitness (base ctx)) :
    (∀ r ∈ readWork ctx w, r.1.1.1 = 0) ∧ (∀ r ∈ hintWork ctx w, r.1.1.1 = 1) := by
  constructor
  · intro r m
    unfold readWork CumulativeInstallation.readSource at m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl
  · intro r m
    unfold hintWork at m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl

/-- Decoded capacities of the physical source arrays under the complete two-terminal verifier. -/
structure Bounds (prior : EnsembleWitness (base ctx)) : Prop where
  readBytes : activeReads (readWork ctx prior) ≤ ctx.limits.readBytes
  writeBytes : 8 * activeReads (hintWork ctx prior) ≤ ctx.limits.writeBytes
  readWidth : activeReads (readWork ctx prior) < 2^48
  writeWidth : activeReads (hintWork ctx prior) < 2^48
  readLimbs : ∀ r ∈ CumulativeInstallation.sourceRows (base ctx) (dispatchSlot ctx) prior, r.2 = 1 → Address.Bounded r.1.payloadLength

/-- Both fixed terminals bound the genuine physical source totals on this witness. A
HINT word consumes eight guest-write bytes, including the mandatory final word. -/
theorem source_bounds (w : EnsembleWitness (assembly ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (funded : w.Balanced .logUp) :
    Bounds ctx (project ctx w) := by
  let prior := project ctx w
  let charge := chargeChannel (p := SP1Prime) (names ctx)
  let state := stateChannel (p := SP1Prime) (names ctx)
  let lay := appended ctx
  have suffix := lay.suffix_components w
  obtain ⟨a,tail,parts,aEq,tails⟩ := List.map_eq_cons_iff.mp suffix
  obtain ⟨t,rfl,tEq⟩ := List.map_eq_singleton_iff.mp tails
  have inWhole (x : Table SP1Field) (m : x ∈ [a,t]) : x ∈ w.tables := List.mem_of_mem_drop (parts ▸ m)
  let adds := a.table.map fun row => valueFromOffset Addition 0 (a.environment row)
  have valid : ∀ r ∈ adds, IsBool r.active ∧ AddressSum.Spec r.sum := by
    intro r member
    obtain ⟨row,here,rfl⟩ := List.mem_map.mp member
    have h := checked a (inWhole a List.mem_cons_self) row here
    rw [aEq] at h
    exact addition_checked (names ctx) _ h
  have distinct := CumulativeInstallation.names_distinct (base ctx)
  have debits : a.interactionsWith charge.toRaw = adds.map (fun r => charge.pulledIfValue r.active r.receipt) := by
    rw [List.map_eq_flatMap]
    simp only [Table.interactionsWith,adds,List.flatMap_map,aEq]
    exact List.flatMap_congr fun row _ => addition_charge (names ctx) distinct _
  have moves : a.interactionsWith state.toRaw = steps (names ctx) adds := by
    simp only [Table.interactionsWith,steps,adds,List.flatMap_map,aEq]
    exact List.flatMap_congr fun row _ => addition_states (names ctx) distinct _
  obtain ⟨read,hint,readCap,hintCap,endsEq⟩ := two_terminals (names ctx) ctx.limits.readBytes (ctx.limits.writeBytes / 8) t tEq (checked t (inWhole t (by simp)))
  have quiet : t.interactionsWith charge.toRaw = [] := by
    apply t.interactionsWith_nil_of_channel_not_mem
    rw [tEq]
    change charge.toRaw ∉ [state.toRaw,state.toRaw]
    have ne : charge.toRaw ≠ state.toRaw := fun eq => distinct (congrArg RawChannel.name eq)
    simp [ne]
  have good := w.balancedChannels_of_balanced fit funded
  have paid := good charge.toRaw (List.mem_cons_of_mem _ List.mem_cons_self)
  have closed := good state.toRaw List.mem_cons_self
  change BalancedInteractions (w.interactionsWith charge.toRaw) at paid
  change BalancedInteractions (w.interactionsWith state.toRaw) at closed
  rw [lay.ledger,parts,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,quiet,List.append_nil,List.append_nil,issued_ledger,debits] at paid
  rw [lay.ledger,parts,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil,state_silent,List.nil_append,moves,endsEq] at closed
  let reads := readWork ctx prior
  let writes := hintWork ctx prior
  have pair : BalancedInteractions (charged (names ctx) (reads ++ writes) adds) := by
    apply BalancedInteractions.of_perm paid
    exact ((List.perm_append_comm (l₁ := writes) (l₂ := reads)).map (fun r => charge.pushedIfValue r.2 r.1)).append_right _
  have ok := project_constraints ctx w checked
  obtain ⟨ra,ha⟩ := two_charged_totals (names ctx) read hint reads writes adds
    (CumulativeInstallation.source_bits (base ctx) (dispatchSlot ctx) prior ok)
    (hint_bits ctx prior ok) (keys ctx prior).1 (keys ctx prior).2 valid pair closed
  have rb := ra.trans_le readCap.2
  have hb := ha.trans_le hintCap.2
  refine ⟨rb,by change 8 * activeReads writes ≤ ctx.limits.writeBytes; omega,
    ra.trans_lt (Address.toNat_lt readCap.1),ha.trans_lt (Address.toNat_lt hintCap.1),?_⟩
  have bits (r) (m : r ∈ reads ++ writes) : IsBool r.2 :=
    (List.mem_append.mp m).elim (CumulativeInstallation.source_bits (base ctx) (dispatchSlot ctx) prior ok r) (hint_bits ctx prior ok r)
  have matched := charge.gated_perm_of_balanced (reads ++ writes) Prod.snd Prod.fst adds Addition.active Addition.receipt bits (fun a m => (valid a m).1) pair
  intro r member active
  let item := (ReadSource.receipt r.1,r.2)
  have present : item ∈ reads := List.mem_map_of_mem (f := fun s => (ReadSource.receipt s.1,s.2)) member
  have found := matched.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) (List.mem_filter.mpr ⟨List.mem_append_left writes present,decide_eq_true active⟩))
  obtain ⟨a,here,eq⟩ := List.mem_map.mp found
  have same : a.sum.right = r.1.payloadLength := congrArg Prod.snd eq
  rw [← same]
  exact (valid a (List.mem_filter.mp here).1).2.2.1

end SP1Clean.Export.NativeShard.SpatialReads.HostResources
