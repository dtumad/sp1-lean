import SP1Clean.Native.Operations.PrivateHintWords
import ToClean.Air.FiniteMembership
import ToClean.Circuit.AssertionList

/-! # Arithmetic lookup into privately opened source words

Every candidate and its eligibility tag are wired from the same bounded queue.
The complete native word can be supplied directly by a physical HINT_READ port.
Setup depends on the two public capacities alone.
-/

namespace SP1Clean.HostHintQueue.PrivateSource
open Circuit Gadgets Air.Flat Semantics.HintQueue

private abbrev Fp := ZMod SP1Prime
variable {nodes bytes : Nat}

/-- One complete HINT_READ word queried against a shared queue opening. -/
abbrev Query (nodes bytes : Nat) := ProvablePair (Input nodes bytes) WordRecord

/-- A source message and its signed field multiplicity. -/
abbrev WeightedWord := ProvablePair WordRecord field

private def positions (nodes bytes : Nat) : List (Fin nodes × Fin (bytes / 8 + 1)) :=
  (List.finRange nodes).flatMap fun i => (List.finRange (bytes / 8 + 1)).map (i, ·)

private theorem mem_positions (i : Fin nodes) (j : Fin (bytes / 8 + 1)) : (i,j) ∈ positions nodes bytes := by
  simp [positions]

private def candidate {R : Type} [Zero R] [One R] [OfNat R 256] [Sub R] [Add R] [Mul R]
    (embed : Fp → R) (q : Input nodes bytes R) (s : Fin nodes × Fin (bytes / 8 + 1)) : WeightedWord R :=
  (record embed (s.1.val+1) s.2.val q.2[s.1], eligible q s.1 s.2.val)

private def lookupInput {R : Type} [Zero R] [One R] [OfNat R 256] [Sub R] [Add R] [Mul R]
    (embed : Fp → R) (x : Query nodes bytes R) :
    FiniteLookup.Input (size WeightedWord) (positions nodes bytes).length R :=
  (toElements (M := WeightedWord) (x.2,1), Vector.ofFn fun i =>
    toElements (M := WeightedWord) (candidate embed x.1 (positions nodes bytes)[i.val]))

private theorem eval_wordActive (env : Environment Fp) (mask : fields bytes (Expression Fp)) (j : Nat) :
    env (wordActive mask j) = wordActive (eval env mask) j := by
  cases j <;> simp [wordActive, ByteBuffer.eval_read, circuit_norm]

private theorem eval_lanes (env : Environment Fp) (data : fields bytes (Expression Fp)) (j : Nat) :
    eval env (lanes data j) = lanes (eval env data) j := by
  ext i hi
  rw [← ProvableType.getElem_eval_fields]
  simp only [lanes, Vector.getElem_ofFn, ByteBuffer.eval_read]

private theorem eval_word (env : Environment Fp) (bs : Vector (Expression Fp) 8) :
    eval env (Word.ofBytes bs) = Word.ofBytes (eval env bs) := by
  ext i hi
  interval_cases i <;> simp only [Word.ofBytes, circuit_norm]

private theorem eval_record (env : Environment Fp) (ptr j : Nat) (b : ByteBuffer.Input bytes (Expression Fp)) :
    eval env (record .const ptr j b) = record id ptr j (eval env b) := by
  have addr (k : Nat) : eval env ((Address.ofNat (p := SP1Prime) k).map Expression.const) =
        Address.ofNat (p := SP1Prime) k := by
    rw [← ProvableType.const_fields, ProvableType.eval_const]
  simp only [record, circuit_norm, eval_word, eval_lanes, eval_wordActive, addr, Vector.map_id_fun, id_eq]

private theorem eval_candidate (env : Environment Fp) (q : Input nodes bytes (Expression Fp)) (s) :
    eval env (candidate .const q s) = candidate id (eval env q) s := by
  obtain ⟨i,j⟩ := s
  have buf := getElem_eval_vector (α := ByteBuffer.Input bytes) env q.2 i.val i.isLt
  simp only [candidate, circuit_norm]
  apply Prod.ext
  · rw [← ProvableStruct.eval_eq_eval, eval_record]
    exact congrArg (record id _ _) buf
  · unfold eligible
    split
    · simp only [circuit_norm, eval_wordActive, ProvableType.getElem_eval_fields]
      have head := congrArg Prod.fst buf
      simpa only [circuit_norm] using congrArg (fun flags => (eval env q.1)[i.val] * wordActive flags j.val) head
    · rfl

private theorem eval_lookupInput (env : Environment Fp) (x : Query nodes bytes (Expression Fp)) :
    eval env (lookupInput .const x) = lookupInput id (eval env x) := by
  have serialized (v : WeightedWord (Expression Fp)) :
      eval env (toElements (M := WeightedWord) v) = toElements (M := WeightedWord) (eval env v) :=
    (ProvableType.eval_fields ..).trans (ProvableType.map_eval_toElements env v)
  simp only [circuit_norm]
  apply Prod.ext
  · simp only [lookupInput, serialized, circuit_norm]
  · apply Vector.ext
    intro i hi
    rw [← getElem_eval_vector (α := fields (size WeightedWord))]
    simp only [lookupInput, Vector.getElem_ofFn, serialized, eval_candidate, circuit_norm]

private theorem lookupInput_spec (x : Query nodes bytes Fp) :
    (FiniteLookup.circuit (size WeightedWord) (positions nodes bytes).length).Spec (lookupInput id x) ↔ Contains x.1 x.2 := by
  change toElements (M := WeightedWord) (x.2,1) ∈ (Vector.ofFn _).toList ↔ _
  simp only [Vector.toList_ofFn, List.mem_ofFn, ProvableType.toElements_inj_iff]
  constructor
  · rintro ⟨t, eqn⟩
    exact ⟨_,_, (congrArg Prod.snd eqn), (congrArg Prod.fst eqn)⟩
  · rintro ⟨i,j,live,same⟩
    obtain ⟨k,hk,eqn⟩ := List.mem_iff_getElem.mp (mem_positions i j)
    exact ⟨⟨k,hk⟩, by rw [eqn]; exact Prod.ext same live⟩

/-- Check a source port and its private queue in a single arithmetic assertion. -/
def lookupCircuit (nodes bytes : Nat) : FormalAssertion Fp (Query nodes bytes) :=
  ((circuit nodes bytes).contramap (J := Query nodes bytes) Prod.fst Prod.fst (fun _ _ => by simp only [circuit_norm])).conjunction
    ((FiniteLookup.circuit (size WeightedWord) (positions nodes bytes).length).contramap (J := Query nodes bytes)
      (lookupInput .const) (lookupInput id) eval_lookupInput)

/-- Source lookup has no caller-supplied semantic assumptions. -/
theorem lookupCircuit_assumptions (x : Query nodes bytes Fp) : (lookupCircuit nodes bytes).Assumptions x :=
  ⟨trivial,trivial⟩

/-- The physical word port must actually occur in the decoded queue, including its
pointer, index, four value limbs and final marker. -/
theorem lookupCircuit_spec (x : Query nodes bytes Fp) :
    (lookupCircuit nodes bytes).Spec x ↔ Valid x.1 ∧ Contains x.1 x.2 :=
  and_congr_right fun _ => lookupInput_spec x

/-- The submitted source port supplies its message and exact field weight. -/
abbrev SourcePorts (nodes bytes count : Nat) := ProvablePair (Input nodes bytes) (ProvableVector WeightedWord count)

private def weightedPort (nodes bytes : Nat) : FormalAssertion Fp (ProvablePair (Input nodes bytes) WeightedWord) :=
  (FiniteLookup.weighted (size WeightedWord) (positions nodes bytes).length).contramap
    (J := ProvablePair (Input nodes bytes) WeightedWord)
    (fun x => (lookupInput .const (x.1,x.2.1),x.2.2))
    (fun x => (lookupInput id (x.1,x.2.1),x.2.2)) (fun env x => by
      have agrees := eval_lookupInput env (nodes := nodes) (bytes := bytes) (x.1,x.2.1)
      simpa only [circuit_norm] using congrArg (fun a => (a, eval env x.2.2)) agrees)

/-- Check the queue once. Bind each nonzero physical publication to its complete
private source word, preserving arbitrary weights and all zero-weight slots. -/
def sourceCircuit (nodes bytes count : Nat) : FormalAssertion Fp (SourcePorts nodes bytes count) :=
  ((circuit nodes bytes).contramap (J := SourcePorts nodes bytes count) Prod.fst Prod.fst
    (fun _ _ => by simp only [circuit_norm])).conjunction ((weightedPort nodes bytes).forEachWith count)

theorem sourceCircuit_spec {count : Nat} (x : SourcePorts nodes bytes count Fp) :
    (sourceCircuit nodes bytes count).Spec x ↔
      Valid x.1 ∧ ∀ e ∈ x.2.toList, e.2 ≠ 0 → Contains x.1 e.1 := by
  change (Valid x.1 ∧ _) ↔ _
  rw [FormalAssertion.forEachWith_spec]
  apply and_congr_right
  intro _
  simp only [List.forall_mem_iff_getElem,Vector.length_toList,Vector.getElem_toList]
  constructor
  · intro checked j hj paid
    exact (lookupInput_spec (x.1,x.2[j].1)).mp ((checked ⟨j,hj⟩).resolve_left paid)
  · intro checked i
    by_cases paid : x.2[i.val].2 = 0
    · exact Or.inl paid
    · exact Or.inr ((lookupInput_spec _).mpr (checked i.val i.isLt paid))

theorem sourceCircuit_assumptions {count : Nat} (x : SourcePorts nodes bytes count Fp) :
    (sourceCircuit nodes bytes count).Assumptions x :=
  ⟨trivial, (FormalAssertion.forEachWith_assumptions ..).mpr (fun _ => trivial)⟩

end SP1Clean.HostHintQueue.PrivateSource
