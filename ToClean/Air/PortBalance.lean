module

public import ToClean.Air.LogUpCircuit
public import ToClean.Circuit.AssertionList
public import ToClean.Circuit.EmittedInteraction

/-! # Exact arithmetic balance of two typed port banks

Connect the original messages and multiplicities from a publisher and a reader to Clean's
signed ledger. Both sides can contain repeated messages, zero weights and arbitrary field
multiplicities. Only the port counts and the message type are fixed by setup.
-/

@[expose] public section
open Clean

namespace Clean.Air.Flat.PortBalance
open Circuit

variable {F : Type} [FiniteField F] [DecidableEq F]
variable (M : TypeMap) [ProvableType M]

/-- Typed messages and their original weights in physical port order. -/
abbrev Ports (n : Nat) := ProvableVector (ProvablePair M field) n
/-- Publishing and consuming ports with independent public capacities. -/
abbrev Input (a b : Nat) := ProvablePair (Ports M a) (Ports M b)

/-- Serialize complete messages and negate the multiplicities of the consuming ports. -/
def encode {R : Type} [Neg R] {a b : Nat} (x : Input M a b R) : LogUpCircuit.Input (size M) (a+b) R :=
  ((x.1.map (fun e => toElements e.1)) ++ (x.2.map (fun e => toElements e.1)),
   (x.1.map Prod.snd) ++ (x.2.map (fun e => -e.2)))

omit [DecidableEq F] in
theorem eval_encode {a b : Nat} (env : Environment F) (x : Var (Input M a b) F) :
    eval env (encode M x) = encode M (eval env x) := by
  apply Prod.ext
  · apply Vector.ext
    intro i hi
    simp only [circuit_norm]
    rw [← getElem_eval_vector (α := fields (size M))]
    by_cases left : i < a
    · simp only [encode,Vector.getElem_append,left,↓reduceDIte,Vector.getElem_map,circuit_norm]
      rw [← getElem_eval_vector (α := ProvablePair M field)]
      simp only [circuit_norm]
    · simp only [encode,Vector.getElem_append,left,↓reduceDIte,Vector.getElem_map,circuit_norm]
      rw [← getElem_eval_vector (α := ProvablePair M field)]
      simp only [circuit_norm]
  · apply Vector.ext
    intro i hi
    by_cases left : i < a
    · simp only [encode,circuit_norm,Vector.getElem_append,left,↓reduceDIte,Vector.getElem_map]
      rw [← getElem_eval_vector (α := ProvablePair M field)]
      simp only [circuit_norm]
    · simp only [encode,circuit_norm,Vector.getElem_append,left,↓reduceDIte,Vector.getElem_map]
      rw [← getElem_eval_vector (α := ProvablePair M field)]
      simp only [circuit_norm]

/-- Run Clean's exact full-message balance assertion on both physical banks. -/
def circuit (a b : Nat) : FormalAssertion F (Input M a b) :=
  (LogUpCircuit.circuit (size M) (a+b)).contramap (encode M) (encode M) (eval_encode M)

/-- The circuit checks exactly the original channel ledger with all physical occurrences. -/
theorem circuit_iff {a b : Nat} (ch : Channel F M) (x : Input M a b F) :
    (circuit M a b).Spec x ↔ LogUpBalanced
      (x.1.toList.map (fun e => ch.emittedValue e.2 e.1) ++ x.2.toList.map (fun e => ch.pulledIfValue e.2 e.1)) := by
  let ledger := x.1.map (fun e => ch.emittedValue e.2 e.1) ++ x.2.map (fun e => ch.pulledIfValue e.2 e.1)
  have same := LogUpCircuit.balanced_iff_logUp (encode M x) (fun i => ledger[i.val])
    (by intro i; by_cases h : i.val < a <;> simp only [ledger,encode,Fin.getElem_fin,Vector.getElem_append,h,↓reduceDIte,Vector.getElem_map] <;> rfl)
    (by intro i; by_cases h : i.val < a <;> simp only [ledger,encode,Fin.getElem_fin,Vector.getElem_append,h,↓reduceDIte,Vector.getElem_map] <;> rfl)
  rw [← Vector.toList_ofFn,Vector.ofFn_getElem] at same
  change LogUpCircuit.Balanced (encode M x) ↔ _
  simpa only [ledger,Vector.toList_append,Vector.toList_map] using same

end Clean.Air.Flat.PortBalance
