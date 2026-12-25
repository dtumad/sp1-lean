module

public import SP1Clean.Proofs.Completeness.MixedTargetLedgers
import ToClean.Air.GuardedLedger

/-! # Funding the verifier's complete tagged snapshot difference

Register and RAM rows select their exact tagged locations. A write followed by a restoration
still produces a physical checker occurrence with coefficient zero.
-/

public section

open Clean

namespace SP1Clean.TraceGen.MixedTargetMemory

open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard Channels
open WriteProbe.SparseBoundary WitnessGeneration

private def loc (r : Terminal SP1Field) := MemoryMsg.locOf r.record

private theorem encoded (r : Terminal SP1Field) (valid : r.Valid) :
    FinalMemoryChange.key r.ram r.record = FinalMemoryChange.encode (loc r) := by
  apply FinalMemoryChange.key_eq_encode _ _ valid.canonical.2
  have same : (loc r).busAddress = r.key := valid.canonical.2.2.symm.trans valid.1
  have canonical := valid.canonical.1
  cases tag : r.ram
  · have upper := valid.register_key tag
    cases h : MemoryMsg.locOf r.record with
    | reg => rfl
    | ram c =>
      rw [show loc r = _ from h] at same
      rw [h] at canonical
      change c.toNat * 8 = _ at same
      exact False.elim ((Nat.not_le_of_lt upper) (same ▸ canonical.1))
  · have lower := (valid.ram_key tag).1
    cases h : MemoryMsg.locOf r.record with
    | ram => rfl
    | reg i =>
      rw [show loc r = _ from h] at same
      change i.toNat = _ at same
      have := i.isLt
      omega

private def selected (changes : List MemLoc) (rs : List (Terminal SP1Field)) :=
  (rs.map loc).filter (fun l => decide (l ∈ changes))

private theorem signed_selection (changes : List MemLoc) (ram : Bool) (rs : List (Terminal SP1Field))
    (valid : ∀ r ∈ rs, r.Valid) (kind : ∀ r ∈ rs, r.ram = ram) (msg : Array SP1Field) :
    balanceOf (rs.map (fun r => EndpointMessage.change.emit ram 1
      ⟨r.record,if loc r ∈ changes then 1 else 0⟩)) msg =
    balanceOf ((selected changes rs).map (fun l => (FinalMemoryChange.channel (p := SP1Prime)).pushedValue (FinalMemoryChange.encode l))) msg := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have key := encoded r (valid r (List.mem_cons_self ..))
    rw [kind r (List.mem_cons_self ..)] at key
    have tail := ih (fun e h => valid e (List.mem_cons_of_mem _ h)) (fun e h => kind e (List.mem_cons_of_mem _ h))
    rw [List.map_cons,balanceOf_cons,tail]
    by_cases used : loc r ∈ changes
    · simp only [selected,List.map_cons,List.filter_cons,used,decide_true,↓reduceIte,balanceOf_cons,EndpointMessage.emit,one_mul,key]
      congr 1
      split <;> split <;> first | rfl | contradiction
    · simp [selected,used,EndpointMessage.emit,Channel.pushedIfValue,Interaction.signedMult]

/-- Register and RAM target groups partition the complete terminal list. -/
theorem terminal_kinds (ts : List (Terminal SP1Field)) :
    ((ts.filter (fun r => r.ram == false)) ++ ts.filter (fun r => r.ram == true)).Perm ts := by
  have neg (b : Bool) : (b == false) = !b := by cases b <;> rfl
  have pos (b : Bool) : (b == true) = b := by cases b <;> rfl
  simpa only [neg,pos,Bool.not_not] using List.filter_append_perm (fun r : Terminal SP1Field => !r.ram) ts

/-- The verifier and both physical target tables balance at the original changed locations.
The exact occurrence count still includes every padded checker row. -/
theorem final_changes (s t : MemorySnapshot) (ts : List (Terminal SP1Field)) (data : ProverData SP1Field)
    (fit : ∀ ram : Bool, demandHeight (ts.filter (fun r => r.ram == ram)).length ≤ UInt64.size)
    (valid : ∀ r ∈ ts, r.Valid)
    (complete : ((ts.map (fun r => MemoryMsg.locOf r.record)).filter (fun l => decide (l ∈ s.changes t))).Perm (s.changes t)) :
    let demand := (s.changes t).map (fun l => (FinalMemoryChange.channel (p := SP1Prime)).pulledValue (FinalMemoryChange.encode l))
    let ledger := demand ++ ((checkTable s t false ts data (fit false)).interactionsWith (FinalMemoryChange.channel (p := SP1Prime)).toRaw ++
      (checkTable s t true ts data (fit true)).interactionsWith (FinalMemoryChange.channel (p := SP1Prime)).toRaw)
    ledger.length = (s.changes t).length + (demandHeight (ts.filter (fun r => r.ram == false)).length +
        demandHeight (ts.filter (fun r => r.ram == true)).length) ∧ LogUpBalanced ledger := by
  intro demand ledger
  let group (ram : Bool) := ts.filter (fun r => r.ram == ram)
  let puts := fun l => (FinalMemoryChange.channel (p := SP1Prime)).pushedValue (FinalMemoryChange.encode l)
  let changes := s.changes t
  have groups : (selected changes (group false) ++ selected changes (group true)).Perm changes := by
    have p := (((terminal_kinds ts).map loc).filter (fun l => decide (l ∈ changes))).trans complete
    simpa only [selected,List.map_append,List.filter_append] using p
  constructor
  · simp only [ledger,demand,List.length_append,List.length_map]
    rw [show ((checkTable s t false ts data (fit false)).interactionsWith (FinalMemoryChange.channel (p := SP1Prime)).toRaw).length = _ from checkTable_sites _ _ _ _ _ _ .change,
      show ((checkTable s t true ts data (fit true)).interactionsWith (FinalMemoryChange.channel (p := SP1Prime)).toRaw).length = _ from checkTable_sites _ _ _ _ _ _ .change]
  · intro msg
    have sums (ram : Bool) : balanceOf ((checkTable s t ram ts data (fit ram)).interactionsWith (FinalMemoryChange.channel (p := SP1Prime)).toRaw) msg =
        balanceOf ((selected changes (group ram)).map puts) msg :=
      (checkTable_sum s t ram ts data (fit ram) .change msg).trans (signed_selection changes ram _ (fun r hr => valid r (List.mem_filter.mp hr).1)
        (fun _ hr => eq_of_beq (List.mem_filter.mp hr).2) msg)
    have paid := (FinalMemoryChange.channel (p := SP1Prime)).logUp_unit_of_perm (groups.map (FinalMemoryChange.encode (p := SP1Prime))) msg
    simp only [List.map_append,List.map_map,Function.comp_def,balanceOf_append] at paid
    simp only [ledger,balanceOf_append,sums]
    change _ + (_ + _) = 0
    rw [add_comm]
    exact paid

end SP1Clean.TraceGen.MixedTargetMemory
