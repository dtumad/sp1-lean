module

public import SP1Clean.Export.BootReaderRows
public import ToClean.Air.TableProjection

/-! # Both outgoing channel reads from their physical cells

The register read uses its row prefix. Each RAM read uses the interval cells of the
eight byte lookups in that row. The outer occupancy bit and the inner activity bit
together determine whether a physical read contributes to its channel.
-/

public section

open Clean

namespace SP1Clean.Export.BootReaderWiring
open Air.Flat Circuit Semantics

open BootReaderRows (registerWidth ramWidth)

private def register {R : Type} [Mul R] (occupied : R) (cells : Vector R registerWidth) : FinalRegisterCheck.RowInput R :=
  let row := TableSlots.readAt FinalRegisterCheck.RowInput 0 (by simp [registerWidth]) cells
  (row.1,occupied * row.2)

private abbrev laneOffset := BootRamBalance.laneOffset (size FinalRamCheck.RowInput)

private theorem laneFits (lane : Fin 8) : laneOffset lane + size MemoryIntervalRow ≤ ramWidth := by
  change size FinalRamCheck.RowInput + lane.val * 93 + 9 ≤ size FinalRamCheck.RowInput + 740
  omega

private def ramRow {R : Type} [Mul R] (occupied : R) (cells : Vector R ramWidth) :
    ProvableVector PrivateRamPort.Port 8 R :=
  let active := (TableSlots.readAt FinalRamCheck.RowInput 0 (by simp [ramWidth]) cells).2
  Vector.ofFn fun lane =>
    (⟨TableSlots.readAt MemoryIntervalRow (laneOffset lane) (laneFits lane) cells,occupied⟩,occupied * active)

private theorem eval_register (env : Environment SP1Field) (a : Expression SP1Field) (r : Var (fields registerWidth) SP1Field) :
    eval env (register a r) = register (env a) (eval env r) := by
  unfold register
  rw [← TableSlots.eval_readAt]
  generalize (TableSlots.readAt FinalRegisterCheck.RowInput 0 (by simp [registerWidth]) r) = row
  obtain ⟨_,_⟩ := row
  simp only [circuit_norm]

private theorem eval_ramRow (env : Environment SP1Field) (a : Expression SP1Field) (r : Var (fields ramWidth) SP1Field) :
    eval env (ramRow a r) = ramRow (env a) (eval env r) := by
  apply Vector.ext
  intro i hi
  rw [← getElem_eval_vector (α := PrivateRamPort.Port)]
  let lane : Fin 8 := ⟨i,hi⟩
  have payload := TableSlots.eval_readAt MemoryIntervalRow (laneOffset lane) (laneFits lane) env r
  have active := congrArg Prod.snd (TableSlots.eval_readAt FinalRamCheck.RowInput 0 (width := ramWidth) (by simp [ramWidth]) env r)
  simp only [circuit_norm] at payload active
  simp only [ramRow, Vector.getElem_ofFn, circuit_norm]
  rw [payload,active]

/-- Register fields and all eight interval pulls, wired from the original bounded blocks. -/
def reads {R : Type} [Mul R] (regs rows : Nat) (blocks : BootReaderRows.Input regs rows R) :
    ProvablePair (ProvableVector FinalRegisterCheck.RowInput regs) (ProvableVector PrivateRamPort.Port (8*rows)) R :=
  (TableSlots.project register blocks.1, (TableSlots.project ramRow blocks.2).flatten.cast (Nat.mul_comm rows 8))

theorem eval_reads (regs rows : Nat) (env : Environment SP1Field)
    (x : Var (BootReaderRows.Input regs rows) SP1Field) :
    eval env (reads regs rows x) = reads regs rows (eval env x) := by
  obtain ⟨⟨ra,rc⟩,⟨ma,mc⟩⟩ := x
  have reg := TableSlots.eval_project (M := FinalRegisterCheck.RowInput) register register
    (fun e a r => by simpa only [circuit_norm] using eval_register e a r) env (ra,rc)
  have ram := TableSlots.eval_project (M := ProvableVector PrivateRamPort.Port 8) ramRow ramRow eval_ramRow env (ma,mc)
  simp only [circuit_norm] at reg ram
  simp only [reads, circuit_norm]
  apply Prod.ext
  · exact reg
  · dsimp only [Prod.snd]
    rw [← ram]
    apply congrArg (Vector.cast _)
    simp only [eval_vector, Vector.map_flatten]
    apply congrArg Vector.flatten
    apply Vector.map_congr_left
    intro v _
    exact (eval_vector (α := PrivateRamPort.Port) env v).symm

private theorem registers_pack (rs : List (Array SP1Field)) {regs : Nat} {xs}
    (packed : BootRegisterBalance.pack? regs rs = some xs) :
    TableSlots.project register (TableSlots.packCells registerWidth regs rs) = xs := by
  have fits := (BootRegisterBalance.pack?_isSome regs rs).mp (packed ▸ rfl)
  apply Vector.toList_inj.mp
  rw [TableSlots.project_packCells _ _ fits, BootRegisterBalance.pack?_rows packed]
  have active (r : Array SP1Field) : register 1 (rowPrefix registerWidth r) = BootRegisterBalance.rowInput r := by
    simp [register, TableSlots.readAt_rowPrefix, BootRegisterBalance.rowInput]
  have vacant : register (0 : SP1Field) (Vector.replicate registerWidth 0) = BootRegisterBalance.inactive := by
    simp only [register, zero_mul, BootRegisterBalance.inactive]
    rfl
  simp only [active,vacant]

private theorem ram_active (cells : Array SP1Field) :
    ramRow 1 (rowPrefix ramWidth cells) = BootRamBalance.ports cells := by
  apply Vector.ext
  intro i hi
  simp [ramRow, TableSlots.readAt_rowPrefix, BootRamBalance.ports, laneOffset]

private theorem ram_vacant : ramRow (0 : SP1Field) (Vector.replicate ramWidth 0) = Vector.replicate 8 (0,0) := by
  apply Vector.ext
  intro i hi
  simp only [ramRow,Vector.getElem_ofFn,Vector.getElem_replicate,zero_mul,TableSlots.readAt_replicate]
  apply congrArg (fun entry : StaticTable.Entry MemoryIntervalRow SP1Field => (entry,(0 : SP1Field)))
  apply ProvableType.toElements_inj_iff.mp
  decide +kernel

private theorem flatten_list {α : Type} {n k : Nat} (v : Vector (Vector α k) n) :
    v.flatten.toList = v.toList.flatMap Vector.toList := by
  simp [Vector.toList,Vector.flatten,List.flatMap_def,Function.comp_def]
  rfl

private theorem ram_pack (ms : List (Array SP1Field)) (rows : Nat) (fits : ms.length ≤ rows) :
    ((TableSlots.project ramRow (TableSlots.packCells ramWidth rows ms)).flatten.cast (Nat.mul_comm rows 8)) =
      BootRamLedger.pack (8 * rows) (BootRamBalance.reads ms) := by
  have len := BootRamBalance.reads_length ms
  apply Vector.toList_inj.mp
  rw [Vector.toList_cast, flatten_list, TableSlots.project_packCells _ _ fits, ram_vacant,
    BootRamLedger.pack_list _ (by omega), List.flatMap_append, List.flatMap_replicate]
  rw [len]
  simp only [ram_active, List.flatMap_map, Vector.toList_replicate, List.flatten_replicate_replicate, BootRamBalance.reads]
  rw [Nat.sub_mul, Nat.mul_comm rows 8, Nat.mul_comm ms.length 8]

/-- On the canonical physical blocks the wired columns reproduce both native channel
decoders, including each of the eight pulls and the exact vacant suffix. -/
theorem reads_pack (regs rows : Nat) (rs ms : List (Array SP1Field)) {xs} (reg : BootRegisterBalance.pack? regs rs = some xs)
    (fits : ms.length ≤ rows) :
    reads regs rows (BootReaderRows.pack regs rows rs ms) =
      (xs,BootRamLedger.pack (8 * rows) (BootRamBalance.reads ms)) :=
  Prod.ext (registers_pack rs reg) (ram_pack ms rows fits)

end SP1Clean.Export.BootReaderWiring
