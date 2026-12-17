module

public import SP1Clean.Export.BoundaryPayloadOrdinaryPorts
import SP1Clean.Export.BoundaryPayloadCpuRows
import SP1Clean.Export.BoundaryPayloadHintPorts

/-! # The complete decoded RAM source multiset on the original witness -/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Soundness NativeCore BoundaryPayload WriteObservationAssembly

/-- The optional RAM message of an original decoded instruction, before the activity filter. -/
@[expose] noncomputable def decodedRam (data : ProverData SP1Field) (row : DecodedInstructionRow SP1Prime) : Option (HostRamAccessChip.Message SP1Field) :=
  let chip := row.toChipRow data
  chip.ramAccess.map (ordinaryMessage chip.view)

private theorem family_on (id : InstructionChipId) (used : id ∈ RamSources.instructions) (data : ProverData SP1Field) (cells : Array SP1Field) :
    let row : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id,cells⟩
    (row.toChipRow data).ramAccess = some (decodedRamAccess row data) := by
  cases id <;> first | rfl | simp [RamSources.instructions] at used

private theorem family_off (id : InstructionChipId) (absent : id ∉ RamSources.instructions) (data : ProverData SP1Field) (cells : Array SP1Field) :
    decodedRam data ⟨supportedChipFor id,cells⟩ = none := by
  cases id <;> first | rfl | simp [RamSources.instructions] at absent

private def activeMessages (rows : List (SP1Field × HostRamAccessChip.Message SP1Field)) :=
  (rows.filter fun r => r.1 = 1).map Prod.snd

private theorem activeMessages_flatMap {A : Type} (xs : List A) (f : A → List (SP1Field × HostRamAccessChip.Message SP1Field)) :
    activeMessages (xs.flatMap f) = xs.flatMap (fun x => activeMessages (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, activeMessages, List.filter_append,List.map_append] at ih ⊢; rw [ih]

private theorem selected_map {A : Type*} {B : Type*} {C : Type*} (xs : List A) (h : A → SP1Field) (g : A → B) (f : B → Option C) (k : A → C)
    (same : ∀ x ∈ xs, f (g x) = some (k x)) :
    ((xs.map fun x => (h x,k x)).filter fun p => p.1 = 1).map Prod.snd =
      ((xs.filter fun x => h x = 1).map g).filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := same x List.mem_cons_self
    have tail := ih (fun a m => same a (List.mem_cons_of_mem _ m))
    by_cases real : h x = 1 <;> simp [real,head,tail]

private theorem per_chip (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) (data : ProverData SP1Field)
    (id : InstructionChipId) :
    let old := supervisor (observed (hostObserver ctx (HintPeaks.readWitness ctx w)))
    let raw := (WriteSourceRegistry.raw old (.ordinary id)).table
    let row (x : Array SP1Field) : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id,x⟩
    (if used : id ∈ RamSources.instructions then activeMessages (ramOccurrences ctx w (.ordinary id used)) else []) =
      (((raw.map row).filter fun r => (r.toChipRow data).is_real = 1).filterMap (decodedRam data)) := by
  intro old raw row
  rw [List.filter_map]
  by_cases used : id ∈ RamSources.instructions
  · rw [dite_eq_left used]
    let t := (sourceSlot ctx (.inl (.ordinary id used))).table w
    have same := ram_source_cells ctx w (.ordinary id used)
    change t.table = raw at same
    have ports (cells : Array SP1Field) :=
      ordinary_port id used t.data cells
    have rawPairs : ramOccurrences ctx w (.ordinary id used) = raw.map (fun cells =>
        let r := row cells
        ((r.toChipRow data).is_real,ordinaryMessage (r.toChipRow data).view (decodedRamAccess r data))) := by
      change (t.table.map _) = _
      rw [same]
      apply List.map_congr_left
      intro x _
      apply (ports x).trans
      simp only [decodedRamAccess, row,DecodedInstructionRow.toChipRow_setData _ t.data data]
    rw [rawPairs]
    let g (x : Array SP1Field) := ordinaryMessage ((row x).toChipRow data).view (decodedRamAccess (row x) data)
    have eqn (x : Array SP1Field) : decodedRam data (row x) = some (g x) := by
      exact congrArg (Option.map (ordinaryMessage ((row x).toChipRow data).view)) (family_on id used data x)
    have result := @selected_map (Array SP1Field) (DecodedInstructionRow SP1Prime) (HostRamAccessChip.Message SP1Field) raw (fun x => ((row x).toChipRow data).is_real) row (decodedRam data) g
      (fun x _ => eqn x)
    exact result
  · rw [dite_eq_right used]
    apply Eq.symm
    apply List.filterMap_eq_nil_iff.mpr
    intro r mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    exact family_off id used data x

private theorem enum {A : Type} (f : (id : InstructionChipId) → id ∈ RamSources.instructions → List A) :
    RamSources.instructions.attach.flatMap (fun i => f i.val i.property) =
      InstructionChipId.all.flatMap (fun id => if h : id ∈ RamSources.instructions then f id h else []) := by rfl

/-- The eleven genuine publisher tables decode precisely the supported ordinary RAM ports
and both HINT_READ word variants of this same arbitrary physical CPU witness. -/
theorem ram_records (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) :
    let host := hostObserver ctx (HintPeaks.readWitness ctx w)
    ramRecords ctx w =
      (LocalCore.activeInstructionRows (cpuCore host)).filterMap (decodedRam (cpuCore host).data) ++
      (cpuWords host).map fun r => (HintReadCoverage.rowInput r).ram.message := by
  intro host
  let data := (cpuCore host).data
  let ordinary := RamSources.instructions.attach.map fun i => RamSources.Family.ordinary i.val i.property
  change activeMessages ((ordinary ++ [RamSources.Family.hint false,.hint true]).flatMap (ramOccurrences ctx w)) = _
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,activeMessages,List.filter_append,List.map_append]
  rw [← List.map_append,← List.filter_append]
  refine congrArg₂ List.append ?_ ?_
  swap
  · convert hint_records ctx w using 1
    apply congrArg (List.map Prod.snd)
    apply List.filter_congr
    intro x _
    simp only [decide_eq_decide]
  change activeMessages (ordinary.flatMap _) = _
  rw [activeMessages_flatMap]
  simp only [ordinary,List.flatMap_map]
  change (RamSources.instructions.attach.flatMap fun i => activeMessages (ramOccurrences ctx w (.ordinary i.val i.property))) = _
  rw [enum (fun id h => activeMessages (ramOccurrences ctx w (.ordinary id h))),LocalCore.activeInstructionRows]
  rw [instruction_rows_from_sources (image := ctx.image) (source := ctx.source) (target := ctx.target) (final := ctx.rebasedHintQueue) host]
  simp only [List.filter_flatMap,List.filterMap_flatMap]
  apply List.flatMap_congr
  intro id _
  exact per_chip ctx w data id

end SP1Clean.Export.NativeShard.SpatialReads.Payload
