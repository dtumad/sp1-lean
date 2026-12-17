module

public import SP1Clean.Native.Operations.CumulativeTables
public import ToClean.Air.GuardedDemandTable

/-! # Canonical physical rows for shared cumulative accounting

Every active stamped charge produces one checked addition. The previous demand table's
unused height can be retained with disabled, all-zero additions. The terminal registry
builds each fixed row at its public ordinal, independently of the claimed totals.
-/

public section

open Clean hiding Table

namespace SP1Clean.CumulativeBudget
open Circuit Air.Flat WitnessGeneration
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] (names : Names)

/-- A clock and a natural amount, encoded only at the physical addition boundary. -/
abbrev Stamped (p : ℕ) := fields 3 (ZMod p) × ℕ

/-- Generate consecutive nonwrapping sums for one resource's actual charge inventory. -/
@[expose] def additions (key : ZMod p) (previous : ℕ) : List (Stamped p) → List (Addition (ZMod p))
  | [] => []
  | (clock,amount) :: tail => ⟨key,clock,row previous amount,1⟩ :: additions key (previous+amount) tail

omit [Fact (2^17 < p)] in
theorem additions_length (key : ZMod p) (previous : ℕ) (work : List (Stamped p)) :
    (additions key previous work).length = work.length := by
  induction work generalizing previous with
  | nil => rfl
  | cons head tail ih => simp [additions,ih]

/-- Both shared channels see the complete stamped inventory and telescoping states. -/
theorem additions_paid (key : ZMod p) (previous : ℕ) (work : List (Stamped p))
    (fits : previous+(work.map Prod.snd).sum < 2^48) :
    (∀ a ∈ additions key previous work, a.active = 1 ∧ AddressSum.Spec a.sum) ∧
    (additions key previous work).map Addition.receipt = work.map (fun i => ((key,i.1),Address.ofNat i.2)) ∧
    (key,Address.ofNat previous) :: (additions key previous work).map Addition.next =
      (additions key previous work).map Addition.prior ++ [(key,Address.ofNat (previous+(work.map Prod.snd).sum))] := by
  induction work generalizing previous with
  | nil => simp [additions]
  | cons head tail ih =>
    obtain ⟨clock,n⟩ := head
    simp only [List.map_cons,List.sum_cons] at fits
    obtain ⟨honest,paid,chain⟩ := ih (previous+n) (by omega)
    simp only [additions,List.map_cons,List.sum_cons,List.cons_append]
    refine ⟨?_,congrArg (List.cons _) paid,?_⟩
    · intro a mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact ⟨rfl,AddressSum.spec_ofNat _ _ (by omega)⟩
      · exact honest _ m
    · simpa only [Addition.prior,Addition.next,row,Nat.add_assoc] using congrArg (List.cons (key,Address.ofNat previous)) chain

/-- Padding has no charge, leaves zero unchanged and disables all three interactions. -/
@[expose] def padding : Addition (ZMod p) := ⟨0,Address.ofNat 0,row 0 0,0⟩

/-- Construct the demand table from the installed circuit and the actual prior table height. -/
@[expose] def additionTable (key : ZMod p) (work : List (Stamped p)) (height : ℕ) (enough : work.length ≤ height)
    (fitsHeight : height ≤ UInt64.size) (data : ProverData (ZMod p)) : Table (ZMod p) :=
  let rows : List (Addition (ZMod p)) := additions key 0 work ++ List.replicate (height-work.length) padding
  have bound : rows.length ≤ UInt64.size := by simp only [rows,List.length_append,additions_length,List.length_replicate]; omega
  Table.ofInputs (additionComponent names) rows data bound (fun _ => trivial)

theorem additionTable_height (key : ZMod p) (work : List (Stamped p)) (height : ℕ) (enough : work.length ≤ height)
    (fitsHeight : height ≤ UInt64.size) (data : ProverData (ZMod p)) :
    (additionTable names key work height enough fitsHeight data).table.length = height := by
  apply (List.length_map ..).trans
  change (additions key 0 work ++ List.replicate (height-work.length) padding).length = height
  simp only [List.length_append,additions_length,List.length_replicate]
  omega

theorem additionTable_valid (key : ZMod p) (work : List (Stamped p)) (height : ℕ) (enough : work.length ≤ height)
    (fitsHeight : height ≤ UInt64.size) (data : ProverData (ZMod p)) (fits : (work.map Prod.snd).sum < 2^48) :
    (additionTable names key work height enough fitsHeight data).Constraints ∧
      (additionTable names key work height enough fitsHeight data).Guarantees := by
  unfold additionTable
  apply Table.ofInputs_valid (additionComponent names) _ _ _ (fun _ => trivial)
  intro r member
  rcases List.mem_append.mp member with active | extra
  · obtain ⟨one,sum⟩ := (additions_paid key 0 work (by simpa)).1 r active
    exact ⟨Or.inr one,sum⟩
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp extra
    exact ⟨Or.inl rfl,AddressSum.spec_ofNat 0 0 (by decide)⟩

omit [Fact (2^17 < p)] in
private theorem terminal_fill {n : ℕ} (limits : Vector ℕ n) (fits : n < UInt64.size) (i : Fin n)
    (last : fields 3 (ZMod p)) :
    (terminalMode names limits fits).FixedAt (UInt64.ofNat i.val) ((registry limits)[i],last,1) := by
  rw [← Witgen.literalRow_evalRow (registry (p := p) limits) fits i]
  apply PreallocatedMode.fixedAt_of_typed_prefix (mode := terminalMode names limits fits)
    (row := Witgen.literalRow (registry limits) .idx) (last,1) rfl
  exact privateWithMultiplicity_unfixed _

/-- The verifier-keyed fixed registry with complete private terminal totals. -/
@[expose] def terminalInputs {n : ℕ} (limits totals : Vector ℕ n) : List (Terminal (ZMod p)) :=
  List.ofFn fun i : Fin n => ((registry limits)[i.val],Address.ofNat totals[i.val],1)

omit [Fact (2^17 < p)] in
private theorem terminalInputs_length {n : ℕ} (limits totals : Vector ℕ n) :
    (terminalInputs (p := p) limits totals).length = n := List.length_ofFn

omit [Fact (2^17 < p)] in
private theorem terminalInputs_get {n : ℕ} (limits totals : Vector ℕ n) (i : ℕ)
    (h : i < n) (hi : i < (terminalInputs (p := p) limits totals).length) :
    (terminalInputs (p := p) limits totals)[i] = ((registry limits)[i],Address.ofNat totals[i],1) :=
  List.getElem_ofFn hi

omit [Fact (2^17 < p)] in
private theorem registry_get {n : ℕ} (limits : Vector ℕ n) (i : Fin n) :
    (registry (p := p) limits)[i.val] = ((i.val : ZMod p),ceiling limits[i.val]) := Vector.getElem_ofFn i.isLt

private theorem terminalInputs_fixed {n : ℕ} (limits totals : Vector ℕ n) (fits : n < UInt64.size)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    let c := terminalComponent names limits fits
    c.FixedRowsMatch ((terminalInputs limits totals).map (c.buildRow · data hint)) := by
  intro c
  apply (c.fixedRowsMatch_buildRows _ _ _ (mode := terminalMode names limits fits) rfl).mpr
  refine ⟨(terminalInputs_length limits totals).trans UInt64.toNat_ofNatLT.symm,?_⟩
  intro i hi
  have h : i < n := terminalInputs_length (p := p) limits totals ▸ hi
  change (terminalMode names limits fits).FixedAt (UInt64.ofNat i) ((terminalInputs (p := p) limits totals)[i]'hi)
  rw [terminalInputs_get (p := p) limits totals i h hi]
  exact terminal_fill names limits fits ⟨i,h⟩ (Address.ofNat totals[i])

/-- Build one physical terminal row per public resource from its final natural total. -/
@[expose] def terminalTable {n : ℕ} (limits totals : Vector ℕ n) (fits : n < UInt64.size) (data : ProverData (ZMod p)) : Table (ZMod p) :=
  let c := terminalComponent names limits fits
  let rows := terminalInputs (p := p) limits totals
  let own := c.inputData rows data
  Table.build c rows own (.empty _) ((terminalInputs_length limits totals).le.trans fits.le)
    (terminalInputs_fixed names limits totals fits own _) (c.inputData_consistent rows data)

theorem terminalTable_height {n : ℕ} (limits totals : Vector ℕ n) (fits : n < UInt64.size) (data : ProverData (ZMod p)) :
    (terminalTable names limits totals fits data).table.length = n :=
  (List.length_map ..).trans (terminalInputs_length limits totals)

theorem terminalTable_valid {n : ℕ} (limits totals : Vector ℕ n) (fits : n < UInt64.size) (data : ProverData (ZMod p))
    (width : ∀ i : Fin n, totals[i.val] < 2^48) (within : ∀ i : Fin n, totals[i.val] ≤ limits[i.val]) :
    (terminalTable names limits totals fits data).Constraints ∧ (terminalTable names limits totals fits data).Guarantees := by
  let c := terminalComponent (p := p) names limits fits
  have honest (own : ProverData (ZMod p)) : ∀ r ∈ terminalInputs limits totals, c.circuit.ProverAssumptions r own (.empty _) := by
    intro r m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    change TerminalValid ((registry limits)[i.val],Address.ofNat totals[i.val],1)
    rw [registry_get limits i]
    refine ⟨rfl,Address.bounded_ofNat _,Address.bounded_ofNat _,?_⟩
    change Address.toNat (Address.ofNat (p := p) totals[i.val]) ≤ Address.toNat (ceiling limits[i.val])
    rw [Address.toNat_ofNat _ (width i),ceiling,Address.toNat_ofNat _ (by omega)]
    have := within i
    have := width i
    omega
  unfold terminalTable
  exact ⟨Table.build_constraints _ _ _ _ _ _ _ (honest _),Table.build_guarantees _ _ _ _ _ _ _ (honest _)⟩

end SP1Clean.CumulativeBudget
