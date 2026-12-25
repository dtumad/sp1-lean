module

public import SP1Clean.Native.Operations.PrivateHintWords
public import ToClean.Air.TaggedLookup
import Mathlib.Tactic.IntervalCases

/-! # Arithmetic lookup into privately opened source words

Every candidate and its eligibility tag are wired from the same bounded queue.
The complete native word can be supplied directly by a physical HINT_READ port.
Setup depends on the two public capacities alone.
-/

public section

open Clean

namespace SP1Clean.HostHintQueue.PrivateSource
open Circuit Gadgets Air.Flat Semantics.HintQueue

variable {nodes bytes : Nat}

/-- One complete HINT_READ word queried against a shared queue opening. -/
abbrev Query (nodes bytes : Nat) := ProvablePair (Input nodes bytes) WordRecord

/-- A source message and its signed field multiplicity. -/
abbrev WeightedWord := ProvablePair WordRecord field

/-- Every candidate word offset for every allocated hint buffer, in lookup order. -/
def positions (nodes bytes : Nat) : List (Fin nodes × Fin (bytes / 8 + 1)) :=
  (List.finRange nodes).flatMap fun i => (List.finRange (bytes / 8 + 1)).map (i, ·)

private theorem mem_positions (i : Fin nodes) (j : Fin (bytes / 8 + 1)) : (i,j) ∈ positions nodes bytes := by
  simp [positions]

private def candidate {R : Type} [Zero R] [One R] [OfNat R 256] [Sub R] [Add R] [Mul R]
    (embed : SP1Field → R) (q : Input nodes bytes R) (s : Fin nodes × Fin (bytes / 8 + 1)) : WeightedWord R :=
  (record embed (s.1.val+1) s.2.val q.2[s.1], eligible q s.1 s.2.val)

private theorem eval_wordActive (env : Environment SP1Field) (mask : fields bytes (Expression SP1Field)) (j : Nat) :
    env (wordActive mask j) = wordActive (eval env mask) j := by
  cases j <;> simp [wordActive, ByteBuffer.eval_read, circuit_norm]

private theorem eval_lanes (env : Environment SP1Field) (data : fields bytes (Expression SP1Field)) (j : Nat) :
    eval env (lanes data j) = lanes (eval env data) j := by
  ext i hi
  rw [← ProvableType.Clean.getElem_eval_fields]
  simp only [lanes, Vector.getElem_ofFn, ByteBuffer.eval_read]

private theorem eval_word (env : Environment SP1Field) (bs : Vector (Expression SP1Field) 8) :
    eval env (Word.ofBytes bs) = Word.ofBytes (eval env bs) := by
  ext i hi
  interval_cases i <;> simp only [Word.ofBytes, circuit_norm]

private theorem eval_record (env : Environment SP1Field) (ptr j : Nat) (b : ByteBuffer.Input bytes (Expression SP1Field)) :
    eval env (record .const ptr j b) = record id ptr j (eval env b) := by
  have addr (k : Nat) : eval env ((Address.ofNat (p := SP1Prime) k).map Expression.const) =
        Address.ofNat (p := SP1Prime) k := by
    rw [← ProvableType.Clean.const_fields, ProvableType.Clean.eval_const]
  simp only [record, circuit_norm, eval_word, eval_lanes, eval_wordActive, addr, Vector.map_id_fun, id_eq]

private theorem eval_candidate (env : Environment SP1Field) (q : Input nodes bytes (Expression SP1Field)) (s) :
    eval env (candidate .const q s) = candidate id (eval env q) s := by
  obtain ⟨i,j⟩ := s
  have buf := getElem_eval_vector (α := ByteBuffer.Input bytes) env q.2 i.val i.isLt
  simp only [candidate, circuit_norm]
  apply Prod.ext
  · rw [← ProvableStruct.Clean.eval_eq_eval, eval_record]
    exact congrArg (record id _ _) buf
  · unfold eligible
    split
    · simp only [circuit_norm, eval_wordActive, ProvableType.Clean.getElem_eval_fields]
      have head := congrArg Prod.fst buf
      simpa only [circuit_norm] using congrArg (fun flags => (eval env q.1)[i.val] * wordActive flags j.val) head
    · rfl

/-- The tagged lookup rows shared by word queries and weighted publications. -/
def wordRows (nodes bytes : Nat) :
    FiniteLookup.TaggedRows SP1Field (Input nodes bytes) WordRecord (positions nodes bytes).length where
  wires q i := candidate .const q (positions nodes bytes)[i.val]
  values q i := candidate id q (positions nodes bytes)[i.val]
  eval_wires env q i := eval_candidate env q _

private theorem wordRows_contains (q : Input nodes bytes SP1Field) (r : WordRecord SP1Field) :
    (wordRows nodes bytes).Contains q r ↔ Contains q r := by
  constructor
  · rintro ⟨t, eqn⟩
    exact ⟨_,_,congrArg Prod.snd eqn,congrArg Prod.fst eqn⟩
  · rintro ⟨i,j,live,same⟩
    obtain ⟨k,hk,eqn⟩ := List.mem_iff_getElem.mp (mem_positions i j)
    refine ⟨⟨k,hk⟩,?_⟩
    change candidate id q (positions nodes bytes)[k] = _
    rw [eqn]
    exact Prod.ext same live

/-- Check a source port and its private queue in a single arithmetic assertion. -/
def lookupCircuit (nodes bytes : Nat) : FormalAssertion SP1Field (Query nodes bytes) :=
  ((circuit nodes bytes).contramap (J := Query nodes bytes) Prod.fst Prod.fst (fun _ _ => by simp only [circuit_norm])).conjunction
    (wordRows nodes bytes).lookup

/-- Source lookup has no caller-supplied semantic assumptions. -/
theorem lookupCircuit_assumptions (x : Query nodes bytes SP1Field) : (lookupCircuit nodes bytes).Assumptions x :=
  ⟨trivial,trivial⟩

/-- The physical word port must actually occur in the decoded queue, including its
pointer, index, four value limbs and final marker. -/
theorem lookupCircuit_spec (x : Query nodes bytes SP1Field) :
    (lookupCircuit nodes bytes).Spec x ↔ Valid x.1 ∧ Contains x.1 x.2 :=
  and_congr_right fun _ => ((wordRows nodes bytes).lookup_spec x).trans (wordRows_contains ..)

/-- The submitted source port supplies its message and exact field weight. -/
abbrev SourcePorts (nodes bytes count : Nat) := ProvablePair (Input nodes bytes) (ProvableVector WeightedWord count)

/-- Authenticate only the weighted word publications when a sibling checks the shared FIFO. -/
@[expose] def wordPublications (nodes bytes count : Nat) : FormalAssertion SP1Field (SourcePorts nodes bytes count) :=
  (wordRows nodes bytes).publications count

/-- Exact membership condition on the weighted word channel. -/
theorem wordPublications_spec {count : Nat} (x : SourcePorts nodes bytes count SP1Field) :
    (wordPublications nodes bytes count).Spec x ↔ ∀ e ∈ x.2.toList, e.2 ≠ 0 → Contains x.1 e.1 :=
  ((wordRows nodes bytes).publications_spec x).trans (by simp only [wordRows_contains])

/-- Execute weighted word checks on the fixed candidate slots. -/
instance wordPublicationsDecidable {count : Nat} (x : SourcePorts nodes bytes count SP1Field) :
    Decidable ((wordPublications nodes bytes count).Spec x) := (wordRows nodes bytes).decidePublications x

/-- Word membership checks are unconditional. -/
theorem wordPublications_assumptions {count : Nat} (x : SourcePorts nodes bytes count SP1Field) :
    (wordPublications nodes bytes count).Assumptions x := (wordRows nodes bytes).publications_assumptions x

/-- Check the queue once. Bind each nonzero physical publication to its complete
private source word, preserving arbitrary weights and all zero-weight slots. -/
@[expose] def sourceCircuit (nodes bytes count : Nat) : FormalAssertion SP1Field (SourcePorts nodes bytes count) :=
  ((circuit nodes bytes).contramap (J := SourcePorts nodes bytes count) Prod.fst Prod.fst
    (fun _ _ => by simp only [circuit_norm])).conjunction (wordPublications nodes bytes count)

theorem sourceCircuit_spec {count : Nat} (x : SourcePorts nodes bytes count SP1Field) :
    (sourceCircuit nodes bytes count).Spec x ↔
      Valid x.1 ∧ ∀ e ∈ x.2.toList, e.2 ≠ 0 → Contains x.1 e.1 := by
  exact and_congr_right fun _ => wordPublications_spec x

theorem sourceCircuit_assumptions {count : Nat} (x : SourcePorts nodes bytes count SP1Field) :
    (sourceCircuit nodes bytes count).Assumptions x :=
  ⟨trivial, wordPublications_assumptions x⟩

end SP1Clean.HostHintQueue.PrivateSource
