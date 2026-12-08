import SP1Clean.FormalModel.Contracts.PublicValues
import Mathlib.Tactic.IntervalCases

/-! # Public fields in a released SP1 Core proof

The v6.10.0 verifier reads exactly 187 field elements per proof shard. The base named
record occupies 160 slots. With `mprotect`, sixteen extra fields precede the proof nonce.
`decode` uses the verifier's layout and ignores the unused suffix of the padded allocation.
-/

namespace SP1Clean.SP1PublicValues
variable {F : Type}

/-- Decode the named fields borrowed by the released verifier from one padded proof record. -/
def decode (layout : SP1PublicValuesLayout) (xs : Vector F 187) : SP1PublicValues F where
  prev_committed_value_digest := (xs.extract 0 32).toChunks 4
  committed_value_digest := (xs.extract 32 64).toChunks 4
  prev_deferred_proofs_digest := xs.extract 64 72
  deferred_proofs_digest := xs.extract 72 80
  pc_start := xs.extract 80 83
  next_pc := xs.extract 83 86
  prev_exit_code := xs[86]
  exit_code := xs[87]
  is_execution_shard := xs[88]
  previous_init_addr := xs.extract 89 92
  last_init_addr := xs.extract 92 95
  previous_finalize_addr := xs.extract 95 98
  last_finalize_addr := xs.extract 98 101
  previous_init_page_idx := xs.extract 101 104
  last_init_page_idx := xs.extract 104 107
  previous_finalize_page_idx := xs.extract 107 110
  last_finalize_page_idx := xs.extract 110 113
  initial_timestamp := xs.extract 113 117
  last_timestamp := xs.extract 117 121
  is_timestamp_high_eq := xs[121]
  inv_timestamp_high := xs[122]
  is_timestamp_low_eq := xs[123]
  inv_timestamp_low := xs[124]
  global_init_count := xs[125]
  global_finalize_count := xs[126]
  global_page_prot_init_count := xs[127]
  global_page_prot_finalize_count := xs[128]
  global_count := xs[129]
  global_cumulative_sum := ⟨xs.extract 130 137, xs.extract 137 144⟩
  prev_commit_syscall := xs[144]
  commit_syscall := xs[145]
  prev_commit_deferred_syscall := xs[146]
  commit_deferred_syscall := xs[147]
  initial_timestamp_inv := xs[148]
  last_timestamp_inv := xs[149]
  is_first_execution_shard := xs[150]
  is_untrusted_programs_enabled := xs[151]
  mprotect := match layout with
    | .base => none
    | .mprotect => some ⟨xs[152], (xs.extract 153 162).toChunks 3, (xs.extract 162 168).toChunks 3⟩
  proof_nonce := match layout with
    | .base => xs.extract 152 156
    | .mprotect => xs.extract 168 172
  empty := match layout with
    | .base => xs.extract 156 160
    | .mprotect => xs.extract 172 176

/-- Reject malformed lengths before reading fields, as the Core verifier does. -/
def decode? (layout : SP1PublicValuesLayout) (xs : Array F) : Option (SP1PublicValues F) :=
  if h : xs.size = 187 then some (decode layout ⟨xs,h⟩) else none

/-- The verifier configuration selects the optional layout fields. -/
theorem decode_conforms {p : Nat} (layout : SP1PublicValuesLayout) (xs : Vector (ZMod p) 187) :
    (decode layout xs).ConformsLayout layout ↔ (layout = .mprotect → FieldBool xs[152]) := by
  cases layout <;> simp [decode, ConformsLayout]

private theorem join_extracts {xs : Array F} {i j k : Nat} (ij : i ≤ j) (jk : j ≤ k) :
    xs.extract i j ++ xs.extract j k = xs.extract i k := by
  rw [Array.extract_append_extract, min_eq_left ij, max_eq_right jk]

private theorem decode_common (layout : SP1PublicValuesLayout) (xs : Vector F 187) :
    (decode layout xs).toBaseVector.toArray = xs.toArray.extract 0 152 ++
      (decode layout xs).proof_nonce.toArray ++ (decode layout xs).empty.toArray := by
  have block86 : #[xs[86], xs[87], xs[88]] = xs.toArray.extract 86 89 := by
    apply Array.ext (by simp)
    intro i hi _
    simp at hi
    interval_cases i <;> simp [Array.getElem_extract]
  have block121 : #[xs[121], xs[122], xs[123], xs[124], xs[125], xs[126], xs[127], xs[128], xs[129]] = xs.toArray.extract 121 130 := by
    apply Array.ext (by simp)
    intro i hi _
    simp at hi
    interval_cases i <;> simp [Array.getElem_extract]
  have block144 : #[xs[144], xs[145], xs[146], xs[147], xs[148], xs[149], xs[150], xs[151]] = xs.toArray.extract 144 152 := by
    apply Array.ext (by simp)
    intro i hi _
    simp at hi
    interval_cases i <;> simp [Array.getElem_extract]
  simp (disch := decide) only [decode, toBaseVector, Vector.toChunks_flatten, Vector.toArray_append,
    Vector.toArray_extract, block86, block121, block144, join_extracts]

/-- Flatten exactly the named fields of the decoded record in its configured Rust layout. -/
def namedFields (v : SP1PublicValues F) : Array F :=
  match v.mprotect with
  | none => v.toBaseVector.toArray
  | some ext => v.toBaseVector.toArray.extract 0 152 ++ #[ext.enable_trap_handler] ++
      ext.trap_context.flatten.toArray ++ ext.untrusted_memory.flatten.toArray ++ v.proof_nonce.toArray ++ v.empty.toArray

/-- Decoding retains all named field elements in order, including all sixteen optional
memory-protection fields. The remaining elements are padding in the proof allocation. -/
theorem namedFields_decode (layout : SP1PublicValuesLayout) (xs : Vector F 187) :
    (decode layout xs).namedFields = xs.toArray.extract 0 (match layout with | .base => 160 | .mprotect => 176) := by
  have handler : #[xs[152]] = xs.toArray.extract 152 153 := by
    apply Array.ext (by simp)
    intro i hi _
    have : i = 0 := by simpa using hi
    subst i
    simp
  cases layout with
  | base =>
    change (decode .base xs).toBaseVector.toArray = _
    rw [decode_common]
    simp (disch := decide) only [decode, Vector.toArray_extract, join_extracts]
  | mprotect =>
    let v := decode .mprotect xs
    have common : (v.toBaseVector.toArray.extract 0 152) = xs.toArray.extract 0 152 := by
      rw [show v = decode .mprotect xs from rfl, decode_common]
      simp [Array.extract_append, Array.extract_extract]
    change v.toBaseVector.toArray.extract 0 152 ++ #[xs[152]] ++ ((xs.extract 153 162).toChunks (n := 3) 3).flatten.toArray ++
      ((xs.extract 162 168).toChunks (n := 2) 3).flatten.toArray ++ (xs.extract 168 172).toArray ++ (xs.extract 172 176).toArray = _
    simp (disch := decide) only [common, Vector.toArray_extract, Vector.toChunks_flatten, handler, join_extracts]

end SP1Clean.SP1PublicValues
