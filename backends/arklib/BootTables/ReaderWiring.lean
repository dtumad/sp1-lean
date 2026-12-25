module

public import CleanArkLib.Wiring
public import SP1Clean.Proofs.Completeness.MixedTargetChecks

/-! # Arithmetic of the installed final memory readers

Changing the target memory changes the typed contract and the fixed columns.
The guarded readers keep the same arithmetic and the same message at every
occurrence, including the eight authenticated bytes of a word.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.ReaderWiring
open Air.Flat Circuit Semantics Soundness Gadgets Channels
open CleanArkLib.TableSystem.Wiring

private theorem bytes (s t : ByteMemory) (name : String) (x : Var Word SP1Field) (k : Nat) :
    ((InitialMemoryLookup.main s (2^48) x name).operations k).constraints =
      ((InitialMemoryLookup.main t (2^48) x name).operations k).constraints ∧
    Same ((InitialMemoryLookup.main s (2^48) x name).operations k).interactions
      ((InitialMemoryLookup.main t (2^48) x name).operations k).interactions := by
  simp only [InitialMemoryLookup.main, circuit_norm]
  rfl

private theorem sameFlatten {n : Nat} {xs ys : Fin n → List (AbstractInteraction SP1Field)}
    (h : ∀ i, Same (xs i) (ys i)) :
    Same (List.ofFn xs).flatten (List.ofFn ys).flatten := by
  simp only [Same, List.map_flatten, List.map_ofFn, Function.comp_def]
  exact congrArg (fun f => (List.ofFn f).flatten) (funext h)

private theorem read_gates (s t : ByteMemory) (name : String) (x : Var Word SP1Field) (k : Nat) :
    ((InitialMemoryRead.main s x name).operations k).constraints =
      ((InitialMemoryRead.main t x name).operations k).constraints := by
  simp only [InitialMemoryRead.main, circuit_norm]
  apply congrArg₂ List.append
  · exact (bytes s t name x k).1
  · apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    apply congrArg₂ List.append rfl
    exact (bytes s t name _ _).1

private theorem read_sites (s t : ByteMemory) (name : String) (x : Var Word SP1Field) (k : Nat) :
    Same ((InitialMemoryRead.main s x name).operations k).interactions
      ((InitialMemoryRead.main t x name).operations k).interactions := by
  simp only [InitialMemoryRead.main, circuit_norm, GeneralFormalCircuit.toSubcircuit_interactions,
    Circuit.interactions_mapFinRange]
  apply Same.append (bytes s t name x k).2
  apply sameFlatten
  intro i
  apply Same.append rfl
  exact (bytes s t name _ _).2

private theorem byte_output (s : ByteMemory) (name : String) (x : Var Word SP1Field) (k : Nat)
    (h : 2^48 < (2^64 : Nat)) :
    (InitialMemoryLookup.circuitNamed s (2^48) h name).output x k =
      (varFromOffset MemoryIntervalRow k : Var MemoryIntervalRow SP1Field).value := rfl

private theorem read_output (s t : ByteMemory) (name : String) (x : Var Word SP1Field) (k : Nat) :
    (InitialMemoryRead.circuitNamed s name).output x k =
      (InitialMemoryRead.circuitNamed t name).output x k := by
  simp only [FormalCircuitBase.output, ← ElaboratedCircuit.output_eq]
  change (InitialMemoryRead.main s x name).output k = (InitialMemoryRead.main t x name).output k
  simp only [InitialMemoryRead.main, circuit_norm, byte_output]

private theorem value_gates (s t : MemorySnapshot) (r : Var MemoryMsg SP1Field) (k : Nat) :
    ((FinalRamValue.main s r).operations k).constraints = ((FinalRamValue.main t r).operations k).constraints := by
  simp only [FinalRamValue.main, circuit_norm, read_output s.memory t.memory]
  refine congrArg₂ List.append (read_gates s.memory t.memory _ _ _) ?_
  rfl

private theorem value_sites (s t : MemorySnapshot) (r : Var MemoryMsg SP1Field) (k : Nat) :
    Same ((FinalRamValue.main s r).operations k).interactions ((FinalRamValue.main t r).operations k).interactions := by
  simp only [FinalRamValue.main, circuit_norm, read_output s.memory t.memory, GeneralFormalCircuit.toSubcircuit_interactions]
  refine Same.append (read_sites s.memory t.memory _ _ _) ?_
  rfl

open TraceGen.MixedTargetMemory

private theorem register_length (s : MemorySnapshot) (r : Var MemoryMsg SP1Field) :
    (FinalRegisterValue.circuit s).localLength r = 0 := rfl

open FinalRegisterCheck in
private theorem register_gates (s t : MemorySnapshot) (r : Var Inputs SP1Field) (k : Nat) :
    ((main s r).operations k).constraints = ((main t r).operations k).constraints := by
  simp only [main, circuit_norm, register_length]
  rfl

open FinalRegisterCheck in
private theorem register_sites (s t : MemorySnapshot) (r : Var Inputs SP1Field) (k : Nat) :
    Same ((main s r).operations k).interactions ((main t r).operations k).interactions := by
  simp only [main, circuit_norm, GeneralFormalCircuit.toSubcircuit_interactions, register_length]
  rfl

open FinalRegisterCheck in
private theorem register (s t : MemorySnapshot) :
    Row (checkComponent s false) (checkComponent t false) := by
  refine ⟨?_, ?_, ?_⟩
  · have length (u : MemorySnapshot) :
        (circuit u).localLength (varFromOffset RowInput 0 : Var RowInput SP1Field) = 0 := rfl
    rw [Component.width, Component.width, GeneralFormalCircuit.size_eq, GeneralFormalCircuit.size_eq]
    exact congrArg (size RowInput + ·) ((length s).trans (length t).symm)
  · rw [Component.constraints_eq, Component.constraints_eq]
    let r : Var RowInput SP1Field := varFromOffset RowInput 0
    change ((Guarded.main (activeCircuit s) (guardSupported s) r).operations (size RowInput)).constraints =
      ((Guarded.main (activeCircuit t) (guardSupported t) r).operations (size RowInput)).constraints
    rw [Guarded.main_constraints, Guarded.main_constraints]
    exact congrArg (fun xs => r.2 * (r.2 - 1) :: xs.map (r.2 * ·)) (register_gates s t r.1 (size RowInput))
  · rw [Component.interactions_eq, Component.interactions_eq]
    let r : Var RowInput SP1Field := varFromOffset RowInput 0
    change Same ((Guarded.main (activeCircuit s) (guardSupported s) r).operations (size RowInput)).interactions
      ((Guarded.main (activeCircuit t) (guardSupported t) r).operations (size RowInput)).interactions
    rw [Guarded.main_interactions, Guarded.main_interactions]
    exact (register_sites s t r.1 (size RowInput)).guard r.2

private theorem ram_length (s : MemorySnapshot) (r : Var MemoryMsg SP1Field) :
    (FinalRamValue.circuit s).localLength r = 740 := rfl

open FinalRamCheck in
private theorem ram_gates (s t : MemorySnapshot) (r : Var Inputs SP1Field) (k : Nat) :
    ((main s r).operations k).constraints = ((main t r).operations k).constraints := by
  simp only [main, circuit_norm, ram_length]
  exact congrArg₂ List.append (value_gates s t r.record k) rfl

open FinalRamCheck in
private theorem ram_sites (s t : MemorySnapshot) (r : Var Inputs SP1Field) (k : Nat) :
    Same ((main s r).operations k).interactions ((main t r).operations k).interactions := by
  simp only [main, circuit_norm, GeneralFormalCircuit.toSubcircuit_interactions, ram_length]
  exact (value_sites s t r.record k).append rfl

open FinalRamCheck in
private theorem ram (s t : MemorySnapshot) :
    Row (checkComponent s true) (checkComponent t true) := by
  refine ⟨?_, ?_, ?_⟩
  · have length (u : MemorySnapshot) :
        (circuit u).localLength (varFromOffset RowInput 0 : Var RowInput SP1Field) = 740 := rfl
    rw [Component.width, Component.width, GeneralFormalCircuit.size_eq, GeneralFormalCircuit.size_eq]
    exact congrArg (size RowInput + ·) ((length s).trans (length t).symm)
  · rw [Component.constraints_eq, Component.constraints_eq]
    let r : Var RowInput SP1Field := varFromOffset RowInput 0
    change ((Guarded.main (activeCircuit s) (guardSupported s) r).operations (size RowInput)).constraints =
      ((Guarded.main (activeCircuit t) (guardSupported t) r).operations (size RowInput)).constraints
    rw [Guarded.main_constraints, Guarded.main_constraints]
    exact congrArg (fun xs => r.2 * (r.2 - 1) :: xs.map (r.2 * ·)) (ram_gates s t r.1 (size RowInput))
  · rw [Component.interactions_eq, Component.interactions_eq]
    let r : Var RowInput SP1Field := varFromOffset RowInput 0
    change Same ((Guarded.main (activeCircuit s) (guardSupported s) r).operations (size RowInput)).interactions
      ((Guarded.main (activeCircuit t) (guardSupported t) r).operations (size RowInput)).interactions
    rw [Guarded.main_interactions, Guarded.main_interactions]
    exact (ram_sites s t r.1 (size RowInput)).guard r.2

/-- The two target readers depend on the snapshot only through the membership contract. -/
theorem readers (s t : MemorySnapshot) (isRam : Bool) :
    Row (checkComponent s isRam) (checkComponent t isRam) := by
  cases isRam
  · exact register s t
  · exact ram s t

end SP1Clean.Export.BootTables.ReaderWiring
