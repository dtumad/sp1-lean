module

public import ToClean.Air.StaticReadCounts

/-! # Reconstructing a preallocated provider from weighted source records

An arithmetic backend can open a sequence of payloads and field weights. Every nonzero
entry must belong to the installed source. The native table is reconstructed by adding
each weight at its original eligible index. The theorem preserves each message balance,
including cancellation, repetitions and unused rows.
-/

@[expose] public section

open Clean

namespace Clean.StaticTable
open Circuit Air.Flat

variable {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row]

/-- Decode the original physical payload and count fields at offset zero. -/
def payloadPort (Row : TypeMap) [ProvableType Row] (env : Environment F) : Row F × F :=
  let r := valueFromOffset (ProvablePair (Entry Row) field) 0 env
  (r.1.payload,r.2)

/-- Exact original source order, retaining unused and duplicate physical rows. -/
def payloadPorts (Row : TypeMap) [ProvableType Row] (physical : Air.Flat.Table F) : List (Row F × F) :=
  physical.table.map fun r => payloadPort Row (physical.environment r)

/-- Extracting port values from native cells preserves the complete target ledger,
including zero-weight occurrences, and authenticates each nonzero payload. -/
theorem payloadPorts_checked (t : StaticTable F Row) (ch : Channel F Row)
    (valid : ∀ r, t.Spec r → ∀ data, ch.Guarantees r data) (bound : t.height < UInt64.size)
    (physical : Air.Flat.Table F) (same : physical.component = t.payloadComponent ch valid bound) (checked : physical.Constraints) :
    (∀ e ∈ payloadPorts Row physical, e.2 ≠ 0 → t.Spec e.1) ∧
      physical.interactionsWith ch.toRaw = (payloadPorts Row physical).map (fun e => ch.emittedValue e.2 e.1) := by
  constructor
  · intro e mem
    obtain ⟨r, present, rfl⟩ := List.mem_map.mp mem
    have assumptions : physical.Assumptions := by
      intro row _
      change physical.component.Assumptions _ _
      rw [same]
      trivial
    have sound := (physical.component.weakSoundness_of_no_guarantees (by rw [same]; rfl)
      (physical.circuitAssumptions_of_assumptions assumptions r present) (checked r present)).1
    rw [same] at sound
    exact sound
  · simp only [Air.Flat.Table.interactionsWith, same, t.payload_emits ch valid bound, payloadPorts,
      ← List.map_eq_flatMap, List.map_map, Function.comp_def]
    rfl

/-- Assign a nonzero weight to its original eligible slot. The destination of a
zero weight is irrelevant, even when its payload is absent from the source. -/
def deposit (t : StaticTable F Row) (entry : Row F × F) (valid : entry.2 ≠ 0 → t.Spec entry.1) : Fin t.height :=
  if paid : entry.2 ≠ 0 then t.requestSlot entry.1 (valid paid) else ⟨0,t.height_pos⟩

private theorem deposit_fixed (t : StaticTable F Row) (entry : Row F × F) (valid : entry.2 ≠ 0 → t.Spec entry.1)
    (paid : entry.2 ≠ 0) : t.fixedEntry (t.deposit entry valid).val = ⟨entry.1,1⟩ := by
  simp only [deposit, dite_eq_left paid, requestSlot_fixed]

/-- Accumulate field weights without expanding them into lists of unit requests. -/
def weightedCounts (t : StaticTable F Row) (xs : List (Row F × F))
    (covered : ∀ x ∈ xs, x.2 ≠ 0 → t.Spec x.1) : Vector F t.height :=
  xs.attach.foldl (fun totals e =>
    let i := t.deposit e.val (covered _ e.property)
    totals.set i.val (totals[i] + e.val.2)) (Vector.replicate t.height 0)

private theorem weights_cons (t : StaticTable F Row) (x : Row F × F) (xs : List (Row F × F))
    (covered : ∀ e ∈ x :: xs, e.2 ≠ 0 → t.Spec e.1) (i : Fin t.height) :
    (t.weightedCounts (x :: xs) covered)[i] =
      (if i = t.deposit x (covered x List.mem_cons_self) then x.2 else 0) +
        (t.weightedCounts xs (fun e he => covered e (List.mem_cons_of_mem _ he)))[i] := by
  have atIndex {α : Type} (es : List α) (index : α → Fin t.height) (weight : α → F)
      (v : Vector F t.height) :
      (es.foldl (fun acc e => acc.set (index e).val (acc[index e] + weight e)) v)[i] =
      v[i] + (es.map fun e => if i = index e then weight e else 0).sum := by
    induction es generalizing v with
    | nil => simp
    | cons a as ih =>
      rw [List.foldl_cons, ih]
      by_cases h : i = index a
      · rw [h]; simp [add_assoc]
      · have ne : i.val ≠ (index a).val := fun eq => h (Fin.ext eq)
        simp [h, Vector.getElem_set_ne _ _ ne.symm]
  have zero : (Vector.replicate t.height (0 : F))[i] = 0 := Vector.getElem_replicate i.isLt
  simp only [weightedCounts, atIndex, zero, zero_add, List.attach_cons, List.map_cons,
    List.map_map, Function.comp_def, List.sum_cons]

private theorem eligible_counts (t : StaticTable F Row) (xs : List (Row F × F))
    (covered : ∀ e ∈ xs, e.2 ≠ 0 → t.Spec e.1) (i : Fin t.height) :
    (t.weightedCounts xs covered)[i] = 0 ∨ (t.fixedEntry i.val).eligible = 1 := by
  induction xs with
  | nil => exact Or.inl (by simp [weightedCounts])
  | cons x xs ih =>
    rw [weights_cons]
    by_cases same : i = t.deposit x (covered x List.mem_cons_self)
    · by_cases zero : x.2 = 0
      · simpa [zero, same] using ih (fun e he => covered e (List.mem_cons_of_mem _ he))
      · exact Or.inr (same ▸ congrArg Entry.eligible (t.deposit_fixed x _ zero))
    · simpa [same] using ih (fun e he => covered e (List.mem_cons_of_mem _ he))

private theorem balance_rows {n : Nat} (ch : Channel F Row) (payload : Fin n → Row F) (weights : Fin n → F) (key : Array F) :
    balanceOf (List.ofFn fun i => ch.emittedValue (weights i) (payload i)) key =
      ∑ i, if (toElements (payload i)).toArray = key then weights i else 0 := by
  let emit := fun i : Fin n => ch.emittedValue (weights i) (payload i)
  have physical : (List.finRange n).map emit = List.ofFn emit := by simp [List.finRange, Function.comp_def]
  change balanceOf (List.ofFn emit) key = _
  rw [← physical, ReaderCounts.balance_map]
  simp only [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_apply, emit,
    Channel.emittedValue, Interaction.signedMult]
  rfl

private theorem balance_counts {Message : TypeMap} [ProvableType Message] (t : StaticTable F Row) (ch : Channel F Message)
    (emitFixed : Entry Row F → Message F) (emit : Row F → Message F) (agrees : ∀ r, emitFixed ⟨r,1⟩ = emit r) (xs : List (Row F × F))
    (covered : ∀ e ∈ xs, e.2 ≠ 0 → t.Spec e.1) (key : Array F) :
    (∑ i : Fin t.height, if (toElements (emitFixed (t.fixedEntry i.val))).toArray = key
      then (t.weightedCounts xs covered)[i] else 0) =
      balanceOf (xs.map fun e => ch.emittedValue e.2 (emit e.1)) key := by
  induction xs with
  | nil => simp [weightedCounts, balanceOf]
  | cons x xs ih =>
    rw [List.map_cons,balanceOf_cons,← ih (fun e he => covered e (List.mem_cons_of_mem _ he))]
    let dest := t.deposit x (covered x List.mem_cons_self)
    have distribute (i : Fin t.height) :
        (if (toElements (emitFixed (t.fixedEntry i.val))).toArray = key then (t.weightedCounts (x::xs) covered)[i] else 0) =
          (if i = dest then (if (toElements (emit x.1)).toArray = key then x.2 else 0) else 0) +
          (if (toElements (emitFixed (t.fixedEntry i.val))).toArray = key
            then (t.weightedCounts xs (fun e he => covered e (List.mem_cons_of_mem _ he)))[i] else 0) := by
      rw [weights_cons]
      by_cases zero : x.2 = 0
      · simp [zero]
      · by_cases same : i = dest
        · subst i
          simp only [dest, t.deposit_fixed x _ zero,agrees]
          split <;> simp
        · simp [dest] at same
          simp [dest, same]
    simp only [distribute, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Channel.emittedValue, Interaction.signedMult]
    rfl

/-- Construct the original provider at its native height and recover exactly the
submitted balance for every message. No range or positivity assumption is placed
on the nonzero field weights. -/
theorem weightedPayload_checked (t : StaticTable F Row) (ch : Channel F Row)
    (valid : ∀ r, t.Spec r → ∀ data, ch.Guarantees r data) (bound : t.height < UInt64.size)
    (xs : List (Row F × F)) (covered : ∀ e ∈ xs, e.2 ≠ 0 → t.Spec e.1) (data : ProverData F) :
    let table := t.buildPayload ch valid bound (fun i => (t.weightedCounts xs covered)[i]) data
    table.Constraints ∧ table.Guarantees ∧ (table.interactionsWith ch.toRaw).length = t.height ∧
      ∀ key, balanceOf (table.interactionsWith ch.toRaw) key =
        balanceOf (xs.map fun e => ch.emittedValue e.2 e.1) key := by
  intro table
  obtain ⟨checked,guarantees⟩ := t.buildPayload_valid ch valid bound _ data (t.eligible_counts xs covered)
  have emitted := t.buildPayload_interactions ch valid bound (fun i => (t.weightedCounts xs covered)[i]) data
  change table.Constraints ∧ table.Guarantees ∧ (table.interactionsWith ch.toRaw).length = t.height ∧ _
  refine ⟨checked,guarantees,emitted ▸ List.length_ofFn,fun key => ?_⟩
  rw [emitted, balance_rows]
  exact t.balance_counts ch Entry.payload id (fun _ => rfl) xs covered key

/-- Accumulate the counts of tagged, signed membership publications at the original indices. -/
def membershipCounts (t : StaticTable F Row) (xs : List (Entry Row F × F))
    (funded : ∀ e ∈ xs, e.2 ≠ 0 → e.1.eligible = 1 ∧ t.Spec e.1.payload) : Vector F t.height :=
  t.weightedCounts (xs.map fun e => (e.1.payload,e.2)) (by
    intro x member paid
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp member
    exact (funded e he paid).2)

/-- Materialize the original tagged AIR from signed, possibly repeated publications.
Every funded eligibility tag is retained in the message balance, including at negative weights. -/
theorem weightedMembership_checked (t : StaticTable F Row) (bound : t.height < UInt64.size)
    (xs : List (Entry Row F × F)) (funded : ∀ e ∈ xs, e.2 ≠ 0 → e.1.eligible = 1 ∧ t.Spec e.1.payload)
    (data : ProverData F) :
    let counts := t.membershipCounts xs funded
    let physical := t.buildMembership bound (fun i => counts[i]) data
    physical.Constraints ∧ physical.Guarantees ∧ (physical.interactionsWith t.channel.toRaw).length = t.height ∧
      ∀ key, balanceOf (physical.interactionsWith t.channel.toRaw) key =
        balanceOf (xs.map fun e => t.channel.emittedValue e.2 e.1) key := by
  intro counts physical
  obtain ⟨valid,guarantees⟩ := t.buildMembership_valid bound (fun i => counts[i]) data (t.eligible_counts _ _)
  have ledger := t.buildMembership_interactions bound (fun i => counts[i]) data
  refine ⟨valid,guarantees,ledger ▸ List.length_ofFn,fun key => ?_⟩
  rw [ledger,balance_rows]
  change (∑ i : Fin t.height, if (toElements (id (t.fixedEntry i.val))).toArray = key
    then (t.weightedCounts _ _)[i] else 0) = _
  rw [t.balance_counts t.channel id (fun r => ⟨r,1⟩) (fun _ => rfl)]
  simp only [List.map_map,Function.comp_def]
  clear ledger valid guarantees physical counts
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,balanceOf_cons,balanceOf_cons,ih (fun e he => funded e (List.mem_cons_of_mem _ he))]
    by_cases zero : x.2 = 0
    · simp [zero,Channel.emittedValue,Interaction.signedMult]
    · obtain ⟨⟨r,on⟩,w⟩ := x
      have tag := (funded _ List.mem_cons_self zero).1
      change on = 1 at tag
      subst on
      rfl

/-- All signed publications from one table at verifier-chosen capacity. -/
abbrev Ports (Row : TypeMap) (capacity : Nat) := ProvableVector (ProvablePair Row field) capacity

/-- Preserve physical order, filling unused publication slots with a zero weight. -/
def packPorts (Row : TypeMap) [ProvableType Row] (capacity : Nat) (physical : Air.Flat.Table F) : Ports Row capacity F :=
  let ports := payloadPorts Row physical
  Vector.ofFn fun i => ports[i.val]?.getD (0,0)

/-- Packing a fitting native table changes its signed ledger only by zero-weight padding. -/
theorem packPorts_list (capacity : Nat) (physical : Air.Flat.Table F) (fits : physical.length ≤ capacity) :
    (packPorts Row capacity physical).toList =
      payloadPorts Row physical ++ List.replicate (capacity - physical.length) (0,0) := by
  have len : (payloadPorts Row physical).length = physical.length := by simp [payloadPorts,Air.Flat.Table.length]
  apply List.ext_getElem
  · simp only [Vector.length_toList,List.length_append,List.length_replicate,len]; omega
  · intro i _ hi
    by_cases h : i < (payloadPorts Row physical).length <;> simp [packPorts,List.getElem_append,h]

/-- Every funded publication must be a member of the semantic table. -/
def Funded (t : StaticTable F Row) {capacity : Nat} (ports : Ports Row capacity F) : Prop :=
  ∀ e ∈ ports.toList, e.2 ≠ 0 → t.Spec e.1

/-- Two provider representations fund the same amount for every complete message. -/
def Funds (ch : Channel F Row) {capacity : Nat} (ports : Ports Row capacity F) (physical : Air.Flat.Table F) : Prop :=
  ∀ key, balanceOf ((ports.toList).map fun e => ch.emittedValue e.2 e.1) key =
    balanceOf (physical.interactionsWith ch.toRaw) key

/-- Honest extraction authenticates each publication and preserves the native balance for every key. -/
theorem packPorts_checked (t : StaticTable F Row) (ch : Channel F Row)
    (valid : ∀ r, t.Spec r → ∀ data, ch.Guarantees r data) (bound : t.height < UInt64.size)
    (physical : Air.Flat.Table F) (same : physical.component = t.payloadComponent ch valid bound)
    (ok : physical.Constraints) {capacity : Nat} (fits : physical.length ≤ capacity) :
    t.Funded (packPorts Row capacity physical) ∧ Funds ch (packPorts Row capacity physical) physical := by
  obtain ⟨members,ledger⟩ := t.payloadPorts_checked ch valid bound physical same ok
  constructor
  · intro e mem paid
    rw [packPorts_list capacity physical fits] at mem
    rcases List.mem_append.mp mem with on | pad
    · exact members e on paid
    · exact (paid (congrArg Prod.snd (List.eq_of_mem_replicate pad))).elim
  · intro key
    rw [packPorts_list capacity physical fits,List.map_append,balanceOf_append,ledger,List.map_replicate]
    have zero (n : Nat) : balanceOf (List.replicate n (ch.emittedValue (0 : F) (0 : Row F))) key = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ,balanceOf_cons,ih]
        split <;> simp [Channel.emittedValue,Interaction.signedMult]
    simp only [zero,add_zero]

/-- A static payload table with the channel and fixed height needed to realize it in an AIR. -/
structure PayloadProvider (F : Type) [FiniteField F] (Row : TypeMap) [ProvableType Row] where
  /-- The native inventory, including its original ordering of repeated entries. -/
  table : StaticTable F Row
  /-- The typed payload channel. -/
  channel : Channel F Row
  valid : ∀ r, table.Spec r → ∀ data, channel.Guarantees r data
  bound : table.height < UInt64.size

namespace PayloadProvider
variable (p : PayloadProvider F Row)

/-- Install the original preallocated native source. -/
def component := p.table.payloadComponent p.channel p.valid p.bound

/-- Materialize the native provider from arbitrary authenticated signed publications. -/
def realize {cap : Nat} (ports : Ports Row cap F) (ok : p.table.Funded ports) (data : ProverData F) : Air.Flat.Table F :=
  p.table.buildPayload p.channel p.valid p.bound (fun i => (p.table.weightedCounts ports.toList ok)[i]) data

/-- Materialization preserves the channel balance at the original physical height. -/
theorem realize_checked {cap : Nat} (ports : Ports Row cap F) (ok : p.table.Funded ports) (data : ProverData F) :
    let t := p.realize ports ok data
    t.component = p.component ∧ t.Constraints ∧ t.Guarantees ∧ t.length = p.table.height ∧ Funds p.channel ports t := by
  intro t
  obtain ⟨valid,guarantees,_,balances⟩ := p.table.weightedPayload_checked p.channel p.valid p.bound ports.toList ok data
  exact ⟨rfl,valid,guarantees,p.table.buildPayload_length ..,fun key => (balances key).symm⟩

/-- Every native realization of this provider has its original physical height. -/
theorem height {t : Air.Flat.Table F} (same : t.component = p.component) : t.length = p.table.height := by
  have fixed := t.fixed_rows_match
  rw [same] at fixed
  exact fixed.1

/-- Its registered payload channel is the only channel on which the provider can publish. -/
theorem silent {t : Air.Flat.Table F} (same : t.component = p.component) {ch : RawChannel F} (other : ch ≠ p.channel.toRaw) :
    t.interactionsWith ch = [] := by
  apply t.interactionsWith_nil_of_channel_not_mem
  rw [same]
  change ch ∉ [p.channel.toRaw]
  simpa only [List.mem_singleton] using other

end PayloadProvider

end Clean.StaticTable
