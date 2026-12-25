module

public import SP1Clean.Export.BootHintCuts

/-! # Symbolic ports for binding the hint lengths

Both sides emit signed weights. At every tape position the message itself
is constant. At every node the weight is its eligibility bit and the message
is its candidate end position. Neither side needs to skip any padding.
-/

public section

open Clean

namespace SP1Clean.Export.BootHintCuts
open Circuit BootHintBalance BootHintSpans

private def fixed (i : Nat) : Var (fields 3) SP1Field :=
  const (M := fields 3) (Address.ofNat i)

/-- A fixed list of expressions in the tags, offsets and tape masks. -/
def ports {n : Nat} (tags : List (Expression SP1Field)) (ss : List (Var Span SP1Field))
    (w : Var (fields (n+1)) SP1Field) : List (AbstractInteraction SP1Field) :=
  (channel.emitted 1 (fixed 0)).toRaw ::
    (((tags.zip ss).reverse.map fun (tag, s) => (channel.emitted tag s.stop).toRaw) ++
    List.ofFn fun i : Fin (n+1) => (channel.emitted (-w[i.val]) (fixed i.val)).toRaw)

theorem ports_length {m n : Nat} (tags : Var (fields m) SP1Field) (ss : Var (ProvableVector Span m) SP1Field)
    (w : Var (fields (n+1)) SP1Field) : (ports tags.toList ss.toList w).length = m + n + 2 := by
  simp [ports, Nat.add_assoc]

theorem ports_legal {n : Nat} (tags : List (Expression SP1Field)) (ss : List (Var Span SP1Field))
    (w : Var (fields (n+1)) SP1Field) :
    ∀ i ∈ ports tags ss w, i.channel = channel.toRaw ∧ i.direction = .push ∧
      ∀ env, i.Requirements env := by
  intro i mem
  simp only [ports, List.mem_cons, List.mem_append, List.mem_map, List.mem_ofFn] at mem
  rcases mem with rfl | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, fun _ _ => trivial⟩

/-- The symbolic ledger uses only the two actual lists of row variables
and the public-width tape. -/
theorem eval_ports {n : Nat} (env : Environment SP1Field)
    (tags : List (Expression SP1Field)) (ss : List (Var Span SP1Field)) (w : Var (fields (n+1)) SP1Field) :
    (ports tags ss w).map (AbstractInteraction.eval env) =
      ledger (tags.map env) (ss.map (eval env)) ++ marked (eval env w) := by
  have paired : ((tags.map env).zip (ss.map (eval env))) =
      (tags.zip ss).map (fun p => (env p.1, eval env p.2)) := by
    induction tags generalizing ss with
    | nil => simp
    | cons tag tags ih => cases ss <;> simp [ih]
  simp only [ports, ledger, marked, paired, List.map_cons, List.cons_append, List.map_append,
    ← List.map_reverse, List.map_map, Function.comp_def, List.map_ofFn, Channel.eval_emitted,
    point, fixed, ProvableType.Clean.eval_const]
  simp only [circuit_norm]

end SP1Clean.Export.BootHintCuts
