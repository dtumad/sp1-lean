module

public import SP1Clean.Export.CumulativeCompilation
public import SP1Clean.Proofs.Completeness.CumulativeFunding

/-! # Raw acceptance of the canonical cumulative resource witness

The original dispatcher pays the generated additions. Their states start at the fixed
origin and end at the generated terminal. Field fit counts both disabled occurrences
and both endpoint occurrences. All remaining channel checks are inherited verbatim.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.CumulativeInstallation
open Circuit Air.Flat CumulativeBudget WriteEffects
attribute [local instance 2000] FiniteField.instDecidableEq
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] {P : TypeMap} [ProvableType P]
  (base : Ensemble (ZMod p) P) (slot : TableSlot base.tables dispatchComponent) (w : EnsembleWitness base)

private abbrev markedWitness := (retained base slot).symm.transport w

private theorem marked_source :
    (markedWitness base slot w).interactionsWith (chargeChannel (names base)).toRaw =
      (readSource base slot w).map fun r => (chargeChannel (names base)).pushedIfValue r.2 r.1 := by
  let same := retained base slot
  let back := same.transport (markedWitness base slot w)
  have arrays : (slot.table back).table = (slot.table w).table :=
    (same.rows (markedWitness base slot w) slot.index).trans (same.symm.rows w ⟨slot.index.val,same.length ▸ slot.index.isLt⟩)
  have rows : sourceRows base slot back = sourceRows base slot w := by simp only [sourceRows,Table.environment,valueFromOffset_fromArray,arrays]
  rw [issued_ledger]
  change (sourceRows base slot back).map _ = _
  rw [rows]
  simp only [readSource,List.map_map,Function.comp_def]

/-- The canonical full raw equations on the two newly registered channels. -/
theorem compile_accounting (limit : ℕ) :
    let next := compile base slot w limit
    let work := stamps base slot w
    let rows := filled 0 work ((slot.table w).table.length - work.length)
    let src := readSource base slot w
    next.interactionsWith (chargeChannel (names base)).toRaw = charged (names base) src rows ∧
    next.interactionsWith (stateChannel (names base)).toRaw = steps (names base) rows ++ ends (names base) 0 (Address.ofNat (activeReads src)) := by
  let name := names base
  let src := readSource base slot w
  let work := stamps base slot w
  let rows := filled 0 work ((slot.table w).table.length-work.length)
  let c := chargeChannel (p := p) name
  let st := stateChannel (p := p) name
  let terminal := terminalTable name #v[limit] #v[activeReads src] (by decide) w.data
  have ne : c.toRaw ≠ st.toRaw := fun eq => names_distinct base (congrArg RawChannel.name eq)
  have quiet : terminal.interactionsWith c.toRaw = [] := by
    apply terminal.interactionsWith_nil_of_channel_not_mem
    change c.toRaw ∉ [st.toRaw,st.toRaw]
    simp [ne]
  obtain ⟨a,b⟩ := additionTable_ledgers name (names_distinct base) 0 work _ (stamps_length base slot w) (slot.table w).length_le w.data
  constructor
  · rw [compile_ledger,marked_source]
    simp only [suffix,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [quiet,List.append_nil,a]
    rfl
  · rw [compile_ledger,marked_state,List.nil_append]
    simp only [suffix,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [b,terminalTable_states]

/-- The two complete raw occurrence counts before removing any disabled physical rows. -/
theorem compile_cost (limit : ℕ) :
    let next := compile base slot w limit
    let height := (slot.table w).table.length
    (next.interactionsWith (chargeChannel (names base)).toRaw).length = 2*height ∧
    (next.interactionsWith (stateChannel (names base)).toRaw).length = 2*(height+1) := by
  let rows := filled 0 (stamps base slot w) ((slot.table w).table.length-(stamps base slot w).length)
  have room := stamps_length base slot w
  have size : rows.length = (slot.table w).table.length := by
    simp only [rows,filled,List.length_append,additions_length,List.length_replicate]; omega
  obtain ⟨charge,state⟩ := compile_accounting base slot w limit
  constructor
  · rw [charge]
    simp only [charged,List.length_append,List.length_map,readSource,sourceRows]
    change (slot.table w).table.length + rows.length = _
    omega
  · rw [state,(List.perm_append_comm ..).length_eq]
    change ((stateChannel (names base)).gatedTransitionLedger (0,Address.ofNat 0)
      (0,Address.ofNat (activeReads (readSource base slot w))) rows Addition.active (fun r => (r.prior,r.next))).length = _
    rw [Channel.gatedTransitionLedger_length,size]

/-- Complete raw field balance for the new buses, from the authentic active source widths. -/
theorem compile_funded_of_bits (limit : ℕ) (bits : ∀ x ∈ readSource base slot w, IsBool x.2) (width : activeReads (readSource base slot w) < 2^48)
    (bounded : ∀ r ∈ sourceRows base slot w, r.2 = 1 → Address.Bounded r.1.payloadLength) :
    let next := compile base slot w limit
    LogUpBalanced (next.interactionsWith (chargeChannel (names base)).toRaw) ∧
      LogUpBalanced (next.interactionsWith (stateChannel (names base)).toRaw) := by
  let src := readSource base slot w
  let work := stamps base slot w
  have issued : ((src.filter (fun r => decide (r.2 = 1))).map Prod.fst) =
      work.map (fun r => (((0 : ZMod p),r.1),Address.ofNat r.2)) := by
    simp only [src,work,readSource,stamps,List.filter_map,List.map_map,Function.comp_def,ReadSource.receipt]
    apply List.map_congr_left
    intro r m
    obtain ⟨inSource,one⟩ := List.mem_filter.mp m
    rw [Address.ofNat_toNat (bounded r inSource (of_decide_eq_true one))]
  have eqSum := sum_stamps base slot w
  have raw := canonical_funding (names base) 0 work ((slot.table w).table.length-work.length) src bits
    (eqSum.trans_lt width) issued
  obtain ⟨a,b⟩ := compile_accounting base slot w limit
  dsimp only
  rw [a,b]
  exact ⟨raw.1,eqSum ▸ raw.2⟩

/-- Checked dispatcher rows supply the same physical Boolean gates for arbitrary witnesses. -/
theorem compile_funded (limit : ℕ) (ok : w.Constraints) (width : activeReads (readSource base slot w) < 2^48)
    (bounded : ∀ r ∈ sourceRows base slot w, r.2 = 1 → Address.Bounded r.1.payloadLength) :
    let next := compile base slot w limit
    LogUpBalanced (next.interactionsWith (chargeChannel (names base)).toRaw) ∧
      LogUpBalanced (next.interactionsWith (stateChannel (names base)).toRaw) :=
  compile_funded_of_bits base slot w limit (source_bits base slot w ok) width bounded

/-- The physical construction lifts a funded witness when its actual source charge is
within the ceiling and the two new occurrence counts fit. The native specialization
obtains both widths and this occurrence capacity from original verifier resources. -/
theorem compile_statement (limit : ℕ) (free : LookupFree base.tables) (ok : w.Constraints)
    (fit : w.InteractionsFit .logUp) (paid : w.Balanced .logUp) (within : activeReads (readSource base slot w) ≤ limit)
    (width : activeReads (readSource base slot w) < 2^48)
    (bounded : ∀ r ∈ sourceRows base slot w, r.2 = 1 → Address.Bounded r.1.payloadLength)
    (room : 2*((slot.table w).table.length+1) < p) :
    (assembly base slot #v[limit] (by decide)).Statement .logUp w.publicInput (compile base slot w limit).heights := by
  let next := compile base slot w limit
  obtain ⟨cc,sc⟩ := compile_cost base slot w limit
  obtain ⟨cb,sb⟩ := compile_funded base slot w limit ok width bounded
  refine ⟨(next.interactionsFit_iff .logUp).mpr ?_,next,rfl,rfl,compile_constraints base slot w limit free ok width within,?_⟩
  · intro ch reg
    rcases List.mem_cons.mp reg with rfl | reg
    · apply decide_eq_true
      rw [show (next.interactionsWith _).length = _ from sc]
      simpa only [ComputableRingChar.char_eq,ZMod.ringChar_zmod_n] using room
    rcases List.mem_cons.mp reg with rfl | prior
    · apply decide_eq_true
      rw [show (next.interactionsWith _).length = _ from cc]
      simp only [ComputableRingChar.char_eq,ZMod.ringChar_zmod_n]
      omega
    · rw [show next.interactionsWith ch = _ from compile_prior base slot w limit ch prior]
      exact fit ch prior
  · intro ch reg
    rcases List.mem_cons.mp reg with rfl | reg
    · exact sb
    rcases List.mem_cons.mp reg with rfl | prior
    · exact cb
    · change LogUpBalanced (next.interactionsWith ch)
      rw [show next.interactionsWith ch = _ from compile_prior base slot w limit ch prior]
      exact paid ch prior

end SP1Clean.Export.CumulativeInstallation
