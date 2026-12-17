module

public import ToClean.Air.StaticMembershipTable
public import ToClean.Air.SlotAssignment

/-! # Physical publications of a fixed membership table

Clean's static membership channel carries the eligibility field in the message. Expose
the actual provider input and count from each physical row, and prove that packing
those values at a public capacity retains the tagged ledger and all signed weights.
-/

@[expose] public section
open Clean

namespace Clean.StaticTable
open Circuit Air.Flat

variable {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row]

/-- Layout of a fixed membership provider at offset zero, including its eligibility field. -/
abbrev MembershipPort (Row : TypeMap) := ProvablePair (Entry Row) field

/-- Read every physical publication in row order. -/
def membershipPorts (Row : TypeMap) [ProvableType Row] (physical : Air.Flat.Table F) : List (MembershipPort Row F) :=
  physical.table.map fun r => valueFromOffset (MembershipPort Row) 0 (physical.environment r)

/-- Serializing the native port recovers every original physical cell. The checked
provider has no auxiliary columns beyond the tagged message and count. -/
theorem membershipPorts_cells (t : StaticTable F Row) (bound : t.height < UInt64.size) (physical : Air.Flat.Table F)
    (same : physical.component = t.component bound) :
    (membershipPorts Row physical).map (fun e => (toElements (M := MembershipPort Row) e).toArray) = physical.table := by
  unfold membershipPorts
  rw [List.map_map,List.map_congr_left (g := id)]
  · exact List.map_id _
  · intro r present
    change (toElements (M := MembershipPort Row) (valueFromOffset _ 0 (physical.environment r))).toArray = r
    rw [valueFromOffset,ProvableType.toElements_fromElements]
    have width : r.size = size (MembershipPort Row) := (physical.uniform_width r present).trans (by rw [same]; rfl)
    apply Array.ext
    · exact (Vector.size_toArray _).trans width.symm
    · intro i _ hi
      change (Vector.mapRange _ _)[i] = _
      rw [Vector.getElem_mapRange,Nat.zero_add]
      change r[i]?.getD 0 = r[i]
      simp [hi]

/-- The native tagged channel emits exactly these messages, at their original field weights. -/
theorem membershipPorts_ledger (t : StaticTable F Row) (bound : t.height < UInt64.size) (physical : Air.Flat.Table F)
    (same : physical.component = t.component bound) :
    physical.interactionsWith t.channel.toRaw = (membershipPorts Row physical).map fun e => t.channel.emittedValue e.2 e.1 := by
  simp only [Air.Flat.Table.interactionsWith,same,t.membership_emits bound,membershipPorts,
    ← List.map_eq_flatMap,List.map_map,Function.comp_def]
  rfl

/-- Every funded physical message carries the original eligibility tag and a native member. -/
theorem membershipPorts_checked (t : StaticTable F Row) (bound : t.height < UInt64.size) (physical : Air.Flat.Table F)
    (same : physical.component = t.component bound) (checked : physical.Constraints) :
    ∀ e ∈ membershipPorts Row physical, e.2 ≠ 0 → e.1.eligible = 1 ∧ t.Spec e.1.payload := by
  have req : physical.ChannelRequirements t.channel.toRaw := by
    have assumptions : physical.Assumptions := by
      intro row _
      change physical.component.Assumptions _ _
      rw [same]
      trivial
    intro row member interaction emitted _
    exact (physical.component.weakSoundness_of_no_guarantees (by rw [same]; rfl)
      (physical.circuitAssumptions_of_assumptions assumptions row member) (checked row member)).2 interaction emitted
  intro e mem paid
  have ledger := t.membershipPorts_ledger bound physical same
  have inside := ledger ▸ List.mem_map_of_mem (f := fun x : MembershipPort Row F => t.channel.emittedValue x.2 x.1) mem
  have charged := (physical.channelRequirements_iff_forall t.channel.toRaw).mp req _ inside
  change e.2 ≠ 0 → (fromElements (M := Entry Row) (toElements e.1)).eligible = 1 ∧
    t.Spec (fromElements (M := Entry Row) (toElements e.1)).payload at charged
  simpa only [ProvableType.fromElements_toElements] using charged paid

/-- Retain all native slots at a public capacity. Free positions have zero multiplicity. -/
def packMembershipPorts (Row : TypeMap) [ProvableType Row] (cap : Nat) (physical : Air.Flat.Table F) :
    ProvableVector (MembershipPort Row) cap F :=
  let es := membershipPorts Row physical
  Vector.ofFn fun i => es[i.val]?.getD (0,0)

/-- Each typed slot serializes to the same cells as the native ensemble packer, including
the zero-filled slots beyond the table. -/
theorem packMembershipPorts_cells (t : StaticTable F Row) (bound : t.height < UInt64.size) (physical : Air.Flat.Table F)
    (same : physical.component = t.component bound) {m : Nat} (i : Fin m) :
    (toElements (M := MembershipPort Row) (packMembershipPorts Row m physical)[i.val]).toArray =
      ((SlotEnsemble.encoded physical m).2[i.val]).toArray := by
  have cells := t.membershipPorts_cells bound physical same
  have arrays : (SlotEnsemble.contents physical).map Vector.toArray = physical.table := by
    simp [SlotEnsemble.contents,List.map_map,Function.comp_def]
  have eq := congrArg (fun rs : List (Array F) => rs[i.val]?) (cells.trans arrays.symm)
  simp only [List.getElem?_map] at eq
  simp only [packMembershipPorts,SlotEnsemble.encoded,TableSlots.pack,Vector.getElem_ofFn]
  cases a : (membershipPorts Row physical)[i.val]? <;> cases b : (SlotEnsemble.contents physical)[i.val]? <;>
    simp only [a,b,Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq,Option.getD_none,Option.getD_some] at eq ⊢
  · have w : physical.component.width = size (MembershipPort Row) := by rw [same]; rfl
    rw [w]
    change ((toElements (M := Entry Row) (fromElements (Vector.replicate (size (Entry Row)) (0 : F)))).append #v[(0 : F)]).toArray = _
    rw [ProvableType.toElements_fromElements]
    change (Array.replicate _ (0 : F)).push 0 = Array.replicate (size (Entry Row) + 1) 0
    simp [Array.replicate_succ]
  · exact eq

theorem packMembershipPorts_list (cap : Nat) (physical : Air.Flat.Table F) (fits : physical.length ≤ cap) :
    (packMembershipPorts Row cap physical).toList =
      membershipPorts Row physical ++ List.replicate (cap-physical.length) (0,0) := by
  have len : (membershipPorts Row physical).length = physical.length := by simp [membershipPorts,Air.Flat.Table.length]
  apply List.ext_getElem
  · simp only [Vector.length_toList,List.length_append,List.length_replicate,len]; omega
  · intro i _ hi
    by_cases h : i < (membershipPorts Row physical).length <;> simp [packMembershipPorts,List.getElem_append,h]

/-- Packing adds only zero-occurrence weight to the native ledger, for every complete message. -/
theorem packMembershipPorts_checked (t : StaticTable F Row) (bound : t.height < UInt64.size) (physical : Air.Flat.Table F)
    (same : physical.component = t.component bound) (checked : physical.Constraints) {cap : Nat} (fits : physical.length ≤ cap) :
    let ps := packMembershipPorts Row cap physical
    (∀ e ∈ ps.toList, e.2 ≠ 0 → e.1.eligible = 1 ∧ t.Spec e.1.payload) ∧
      ∀ key, balanceOf (ps.toList.map fun e => t.channel.emittedValue e.2 e.1) key = balanceOf (physical.interactionsWith t.channel.toRaw) key := by
  intro ps
  have packed := packMembershipPorts_list (Row := Row) cap physical fits
  constructor
  · intro e mem paid
    rw [show ps.toList = _ from packed] at mem
    rcases List.mem_append.mp mem with used | extra
    · exact t.membershipPorts_checked bound physical same checked e used paid
    · exact (paid (congrArg Prod.snd (List.eq_of_mem_replicate extra))).elim
  · intro key
    rw [show ps.toList = _ from packed,List.map_append,balanceOf_append,t.membershipPorts_ledger bound physical same,List.map_replicate]
    have zero (n : Nat) : balanceOf (List.replicate n (t.channel.emittedValue (0 : F) (0 : Entry Row F))) key = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ,balanceOf_cons,ih]
        split <;> simp [Channel.emittedValue,Interaction.signedMult]
    simp only [zero,add_zero]

end Clean.StaticTable
