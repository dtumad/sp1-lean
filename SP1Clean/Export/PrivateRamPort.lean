module

public import SP1Clean.Export.PrivateRamInterval
public import SP1Clean.Export.PrivateFinalMemory
public import ToClean.Air.FiniteMembership

/-! # Signed publications to the target RAM provider

A private certificate authenticates one genuine interval in the common opening. The
physical message must match its full payload and eligibility tag at any nonzero
multiplicity. At zero weight a genuine auxiliary interval can accompany any message.
-/

public section

open Clean

namespace SP1Clean.Export.PrivateRamPort
open Circuit Air.Flat Semantics FinalMemoryChange

/-- A native static-table message and its signed channel multiplicity. -/
abbrev Port := ProvablePair (StaticTable.Entry MemoryIntervalRow) field
/-- Both the independent physical message and its certificate. -/
abbrev Input (s : MemorySnapshot) (n : Nat) := ProvablePair (PrivateRamInterval.Input s n) Port

private abbrev Tagged := StaticTable.Entry MemoryIntervalRow

private def eligible {R : Type} [One R] (row : MemoryIntervalRow R) : Tagged R := ⟨row,1⟩

private def query {R : Type} [One R] (row : MemoryIntervalRow R) (port : Port R) :
    ProvablePair (FiniteLookup.Input (size Tagged) 1) field R :=
  ((toElements (M := Tagged) port.1,Vector.replicate 1 (toElements (M := Tagged) (eligible row))),port.2)

private theorem eval_query (env : Environment SP1Field) (row : Var MemoryIntervalRow SP1Field) (port : Var Port SP1Field) :
    eval env (query row port) = query (eval env row) (eval env port) := by
  have serial (t : Var Tagged SP1Field) : eval env (toElements (M := Tagged) t) = toElements (M := Tagged) (eval env t) :=
    (ProvableType.Clean.eval_fields ..).trans (ProvableType.Clean.map_eval_toElements (α := Tagged) env t)
  have oneRow : ProvableStruct.Clean.eval env (eligible row) = eligible (ProvableStruct.Clean.eval env row) := by
    simp [eligible,circuit_norm]
  simp only [query,circuit_norm,serial,oneRow]

/-- Authenticate the interval and compare the physical message at its original field weight. -/
def circuit (s : MemorySnapshot) (n : Nat) : FormalAssertion SP1Field (Input s n) :=
  ((PrivateRamInterval.circuit s n).contramap (J := Input s n) Prod.fst Prod.fst (fun env x => by simp only [circuit_norm])).conjunction
    ((FiniteLookup.weighted (size Tagged) 1).contramap (J := Input s n)
      (fun x => query x.1.1.2.row x.2) (fun x => query x.1.1.2.row x.2)
      (fun env x => by simpa only [circuit_norm] using eval_query env x.1.1.2.row x.2))

theorem assumptions (s : MemorySnapshot) {n : Nat} (x : Input s n SP1Field) : (circuit s n).Assumptions x :=
  ⟨PrivateRamInterval.assumptions s x.1,trivial⟩

private theorem circuit_spec (s : MemorySnapshot) {n : Nat} (x : Input s n SP1Field) : (circuit s n).Spec x ↔
    (PrivateRamInterval.circuit s n).Spec x.1 ∧ (x.2.2 = 0 ∨ x.2.1 = eligible x.1.1.2.row) := by
  change (_ ∧ (_ ∨ _ ∈ (Vector.replicate 1 _).toList)) ↔ _
  simp [query,FormalAssertion.contramap,ProvableType.toElements_inj_iff]

/-- Soundness on arbitrary raw slots uses the native signed-publication check. -/
theorem sound (s : MemorySnapshot) {n : Nat} {x : Input s n SP1Field} (ok : (circuit s n).Spec x) :
    PrivateFinalMemory.checkRamPort s (x.1.1.1.toList.filterMap decodeSlot) x.2.1 x.2.2 = true := by
  obtain ⟨valid,paid⟩ := (circuit_spec s x).mp ok
  simp only [PrivateFinalMemory.checkRamPort,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,PrivateFinalMemory.checkRamRow_iff]
  rcases paid with zero | same
  · exact Or.inl zero
  · rw [same]
    exact Or.inr ⟨rfl,PrivateRamInterval.sound s valid⟩

/-- Compile a native physical publication into its auxiliary interval certificate. For a
zero-weight message the first native interval suffices. -/
@[expose] def certificate? (s t : MemorySnapshot) {n : Nat} (slots : Vector (Option (MemLoc × BitVec 64)) n) (port : Port SP1Field) :
    Option (PrivateRamInterval.Input s n SP1Field) :=
  let rows := t.memory.intervals (2^48)
  (rows.find? fun r => port.2 == 0 || (port.1.eligible == 1 && r.encode == port.1.payload)).map
    (PrivateRamInterval.populate s t slots)

/-- Every certificate selected by the compiler satisfies the signed assertion on the
given opening. Zero-weight slots can carry an unencodable value or tag. -/
theorem certificate?_sound (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (port : Port SP1Field) {cert} (found : certificate? s t slots port = some cert) :
    cert.1.1 = slots.map encodeSlot ∧ (circuit s n).Spec (cert,port) := by
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp found
  have paid := List.find?_some hr
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at paid
  refine ⟨rfl,(circuit_spec s _).mpr ⟨PrivateRamInterval.complete s t opened r (List.mem_of_find?_eq_some hr),?_⟩⟩
  rcases paid with zero | ⟨on,payload⟩
  · exact Or.inl zero
  · exact Or.inr (by
      change port.1 = eligible r.encode
      obtain ⟨⟨row,tag⟩,weight⟩ := port
      change r.encode = row at payload
      change tag = 1 at on
      rw [← payload,on]
      rfl)

/-- The executable compiler finds an auxiliary witness for exactly the permitted
publications of the native target, at either sign of the field multiplicity. -/
theorem certificate?_isSome_iff (s t : MemorySnapshot) {n : Nat} (slots : Vector (Option (MemLoc × BitVec 64)) n)
    (port : Port SP1Field) : (certificate? s t slots port).isSome = true ↔
    port.2 = 0 ∨ (port.1.eligible = 1 ∧ (t.memory.fixedTable (2^48)).Spec port.1.payload) := by
  simp only [certificate?,Option.isSome_map,List.isSome_find?,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq, ByteMemory.fixedTable_spec]
  constructor
  · rintro ⟨r,member,zero | ⟨on,payload⟩⟩
    · exact Or.inl zero
    · exact Or.inr ⟨on,r,member,payload⟩
  · rintro (zero | ⟨on,r,member,eq⟩)
    · obtain ⟨r,member,_⟩ := t.memory.intervals_complete (2^48) 0 (by decide)
      exact ⟨r,member,Or.inl zero⟩
    · exact ⟨r,member,Or.inr ⟨on,eq⟩⟩

/-- The arithmetic publication language on a canonical opening, including zero and
negative field multiplicities. -/
theorem language_iff (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots) (port : Port SP1Field) :
    (∃ cert : PrivateRamInterval.Input s n SP1Field, cert.1.1 = slots.map encodeSlot ∧ (circuit s n).Spec (cert,port)) ↔
    port.2 = 0 ∨ (port.1.eligible = 1 ∧ (t.memory.fixedTable (2^48)).Spec port.1.payload) := by
  constructor
  · rintro ⟨cert,fields,ok⟩
    obtain ⟨valid,weight | same⟩ := (circuit_spec s _).mp ok
    · exact Or.inl weight
    · exact Or.inr ⟨congrArg StaticTable.Entry.eligible same,(PrivateRamInterval.language_iff s t opened _).mp
        ⟨cert,fields,(congrArg StaticTable.Entry.payload same).symm,valid⟩⟩
  · intro valid
    obtain ⟨cert,found⟩ := Option.isSome_iff_exists.mp ((certificate?_isSome_iff s t slots port).mpr valid)
    exact ⟨cert,certificate?_sound s t opened port found⟩

end SP1Clean.Export.PrivateRamPort
