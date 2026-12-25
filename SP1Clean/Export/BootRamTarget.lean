module

public import SP1Clean.Export.BootRamBytes
public import SP1Clean.Export.BootRamPartition

/-! # Authenticating an ordered RAM bank from the same edits as the endpoint

The public source contributes its own intervals once. Each edit contributes
eight signed unit intervals. Every row of the padded target contributes its
two endpoints, including real zero bytes and slots with a zero lookup count.
Both the checker and its port layout are independent of the private target.
-/

public section

open Clean

namespace SP1Clean.Export.BootRamTarget
open Circuit Semantics BootRamEdges BootRamShape

variable {n m : Nat}

/-- Public intervals of the initial memory image. -/
@[expose] def source (s : MemorySnapshot) : List (MemoryIntervalRow SP1Field) :=
  (s.memory.intervals (2^48)).map MemoryInterval.encode

/-- The only interactions beyond the existing edit check are two endpoints
for each source interval, edited byte lane, and public target slot. -/
def ports (s : MemorySnapshot) (edits : Var (BootRamBytes.Input n) SP1Field)
    (bank : Var (BootRamShape.Input m) SP1Field) : List (AbstractInteraction SP1Field) :=
  BootRamEdges.ports false ((source s).map (const (M := MemoryIntervalRow)) ++ BootRamBytes.rows edits) ++
    BootRamEdges.ports true (bank.2.toList.map Prod.snd)

theorem ports_length (s : MemorySnapshot) (edits : Var (BootRamBytes.Input n) SP1Field)
    (bank : Var (BootRamShape.Input m) SP1Field) :
    (ports s edits bank).length = 2 * ((s.memory.intervals (2^48)).length + n * 8 + m) := by
  simp only [ports, List.length_append, BootRamEdges.ports_length, source, List.length_map,
    Vector.length_toList, Nat.mul_add]
  rw [BootRamBytes.rows_length edits]

/-- The public relation, evaluated on the edit and RAM openings. -/
@[expose] def Valid (s : MemorySnapshot) (edits : BootRamBytes.Input n SP1Field) (bank : BootRamShape.Input m SP1Field) :=
  (BootRamBytes.circuit n).Spec edits ∧ (BootRamShape.circuit m).Spec bank ∧
  LogUpBalanced (ledger false (source s ++ BootRamBytes.rows edits) ++ ledger true (bank.2.toList.map Prod.snd))

theorem valid_iff_evaluated (s : MemorySnapshot) (edits : Var (BootRamBytes.Input n) SP1Field)
    (bank : Var (BootRamShape.Input m) SP1Field) (env : Environment SP1Field) :
    Valid s (eval env edits) (eval env bank) ↔
    (BootRamBytes.circuit n).Spec (eval env edits) ∧ (BootRamShape.circuit m).Spec (eval env bank) ∧
    LogUpBalanced ((ports s edits bank).map (AbstractInteraction.eval env)) := by
  rw [ports, List.map_append, eval_ports, eval_ports, List.map_append, BootRamBytes.eval_rows]
  have image : ((source s).map (const (M := MemoryIntervalRow))).map (eval env) = source s := by
    simp only [List.map_map, Function.comp_def, ProvableType.Clean.eval_const]
    exact List.map_id _
  rw [image, Valid]
  have mapped : (eval env bank).2 = bank.2.map (eval env) := by
    rw [← eval_vector (α := Mark)]
    simp only [circuit_norm]
  rw [mapped, Vector.toList_map]
  simp only [circuit_norm, List.map_map, Function.comp_def]

variable {s : MemorySnapshot} {x : BootChangeCheck.Input n SP1Field}
variable {counts : BootChangeCheck.Counts s SP1Field} {w : ProvableVector BootRamBytes.Witness n SP1Field}

private theorem patched (ok : BootChangeCheck.Valid s x counts)
    (bytes : (BootRamBytes.circuit n).Spec (x.1, w)) (q : Nat) :
    total (source s ++ BootRamBytes.rows (x.1, w)) q =
    if q < 2^48 then (((s.applyPatch (BootChangeCheck.entries x.1.1)).memory.read q).toNat : SP1Field) else 0 := by
  obtain ⟨slots, eq, valid⟩ := BootChangeCheck.extract ok
  have minimal : s.minimalPatch (BootChangeCheck.entries x.1.1) = true := by
    rw [eq, BootChangeCheck.entries_encode]
    exact valid
  simp only [MemorySnapshot.minimalPatch, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at minimal
  rw [total_append, source, total_image, BootRamBytes.rows_total ok bytes]
  split
  · rw [total_patch _ _ minimal.1, add_sub_cancel]
  · next large =>
    rw [outside_patch _ _ (fun e h => (minimal.2 e h).1) q (by omega), zero_add]

private theorem pad (k : Nat) (rs : List MemoryInterval) (q : Nat) :
    total ((rs.map active ++ List.replicate k blank).map Prod.snd) q =
      total (rs.map (MemoryInterval.encode (p := SP1Prime))) q := by
  rw [List.map_append, List.map_replicate, List.map_map, total_append]
  have empty : total (List.replicate k blank.2) q = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      change atByte q blank.2 + total (List.replicate k blank.2) q = 0
      rw [ih, add_zero, atByte]
      split <;> rfl
  rw [empty, add_zero]
  rfl

private theorem balanced_iff (ok : BootChangeCheck.Valid s x counts)
    (bytes : (BootRamBytes.circuit n).Spec (x.1, w))
    {rs : List MemoryInterval} (part : MemoryInterval.Partition (2^48) 0 none rs) (k : Nat) :
    LogUpBalanced (ledger false (source s ++ BootRamBytes.rows (x.1, w)) ++
      ledger true ((rs.map active ++ List.replicate k blank).map Prod.snd)) ↔
    rs = (s.applyPatch (BootChangeCheck.entries x.1.1)).memory.intervals (2^48) := by
  rw [ledger_iff, ← canonical_iff (p := SP1Prime) _ part]
  · exact forall_congr' fun q => forall_congr' fun _ => by rw [patched ok bytes, pad, eq_comm]
  · rw [List.forall_mem_append]
    exact ⟨encoded_bounded (s.memory.intervals_partition _), BootRamBytes.rows_bounded bytes⟩
  · rw [List.map_append, List.map_replicate, List.map_map, List.forall_mem_append]
    refine ⟨encoded_bounded part, fun r h => ?_⟩
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
    exact ⟨Word.isU64_ofBitVec64 _, Word.isU64_ofBitVec64 _, le_rfl⟩

/-- A native memory determines every tag, payload and padding position. -/
@[expose] def Canonical (t : ByteMemory) (bank : BootRamShape.Input m SP1Field) : Prop :=
  let rs := t.intervals (2^48)
  rs.length ≤ m ∧ 2 ^ Nat.clog 2 rs.length ≤ m ∧
    (∀ i : Fin m, bank.1[i.val] = if i.val < 2 ^ Nat.clog 2 rs.length then 1 else 0) ∧
    bank.2.toList = rs.map active ++ List.replicate (m-rs.length) blank

/-- A canonical bank can use the computed byte columns with any valid edit advice. -/
theorem supply_valid (ok : BootChangeCheck.Valid s x counts) {bank : BootRamShape.Input m SP1Field}
    (canonical : Canonical (s.applyPatch (BootChangeCheck.entries x.1.1)).memory bank) :
    Valid s (x.1, BootRamBytes.supply s x.1.1) bank := by
  obtain ⟨fit, padded, flags, table⟩ := canonical
  have bytes := BootRamBytes.supply_valid ok
  have part := (s.applyPatch (BootChangeCheck.entries x.1.1)).memory.intervals_partition (2^48)
  refine ⟨bytes, (BootRamShape.circuit_spec bank).mpr ⟨_, part, fit, padded, flags, table⟩, ?_⟩
  rw [table]
  exact (balanced_iff ok bytes part _).mpr rfl

/-- Exact language on an already authenticated edit opening, in both directions.
No validity of the physical table or of any target row is assumed. -/
theorem accepts_iff (ok : BootChangeCheck.Valid s x counts) (bank : BootRamShape.Input m SP1Field) :
    (∃ w, Valid s (x.1, w) bank) ↔
    Canonical (s.applyPatch (BootChangeCheck.entries x.1.1)).memory bank := by
  constructor
  · rintro ⟨w, bytes, shape, balance⟩
    obtain ⟨rs, part, fit, padded, flags, table⟩ := (BootRamShape.circuit_spec bank).mp shape
    rw [table] at balance
    obtain rfl := (balanced_iff ok bytes part _).mp balance
    exact ⟨fit, padded, flags, table⟩
  · exact fun canonical => ⟨_, supply_valid ok canonical⟩

end SP1Clean.Export.BootRamTarget
