module

public import CleanArkLib.Slots

/-! # Arithmetic identity of two channel installations

A Clean channel carries semantic predicates used in the local soundness
proof. These predicates can mention a private snapshot. For polynomial
balance we compare the name, arity, sign, multiplicity expression and
every message expression, preserving their order. None of the typed
circuits or their proof obligations is changed.
-/

@[expose] public section

open Clean

namespace CleanArkLib.TableSystem.Wiring
open Circuit Air.Flat

variable {F : Type} [FiniteField F]

/-- Exactly the data of one occurrence that enter the channel polynomial. -/
def site (i : AbstractInteraction F) :=
  (i.channel.name, i.channel.arity, i.direction, i.mult, i.msg.toList)

/-- The order includes repeated messages and every zero-weight occurrence. -/
def Same (xs ys : List (AbstractInteraction F)) : Prop := xs.map site = ys.map site

variable {xs ys : List (AbstractInteraction F)}

omit [FiniteField F] in
theorem Same.count (same : Same xs ys) (name : String) :
    xs.countP (fun i => i.channel.name == name) = ys.countP (fun i => i.channel.name == name) := by
  have eq := congrArg (fun zs => zs.countP (fun i => i.1 == name)) same
  simpa only [List.countP_map, Function.comp_def, site] using eq

omit [FiniteField F] in
theorem Same.append {us vs : List (AbstractInteraction F)} (first : Same xs ys) (last : Same us vs) :
    Same (xs ++ us) (ys ++ vs) := by
  rw [Same, List.map_append, List.map_append, show xs.map site = ys.map site from first,
    show us.map site = vs.map site from last]

omit [FiniteField F] in
/-- Extend an occurrence-wise equality to a complete list of arithmetic operations. -/
private theorem lift (f : AbstractInteraction F → AbstractInteraction F)
    (preserves : ∀ a b, site a = site b → site (f a) = site (f b))
    (same : Same xs ys) : Same (xs.map f) (ys.map f) := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ys = [] := List.map_eq_nil_iff.mp (Eq.symm same)
    rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp [Same] at same
    | cons y ys =>
      obtain ⟨front, rest⟩ := List.cons.inj same
      exact congrArg₂ List.cons (preserves x y front) (ih rest)

/-- The same row substitution preserves the complete occurrence list. -/
theorem Same.onCells {n : Nat} (same : Same xs ys) (cells : Var (fields n) F) :
    Same (xs.map (ChannelWiring.onCells cells)) (ys.map (ChannelWiring.onCells cells)) := by
  apply lift _ _ same
  intro a b eq
  simp only [site, Prod.mk.injEq] at eq
  simp only [site, ChannelWiring.onCells, Vector.toList_map, eq.1, eq.2.1, eq.2.2.1, eq.2.2.2.1, eq.2.2.2.2]

omit [FiniteField F] in
/-- Occupancy multiplies the original weight without changing any message. -/
theorem Same.guard (same : Same xs ys) (flag : Expression F) :
    Same (xs.map (AbstractInteraction.guard flag)) (ys.map (AbstractInteraction.guard flag)) := by
  apply lift _ _ same
  intro a b eq
  simp only [site, Prod.mk.injEq] at eq
  simp only [site, AbstractInteraction.guard, eq.1, eq.2.1, eq.2.2.1, eq.2.2.2.1, eq.2.2.2.2]

theorem Same.slot {n : Nat} {a b : Operations F} (same : Same a.interactions b.interactions)
    (row : Var (TableSlots.Slot n) F) :
    Same (TableSlots.ledger a row) (TableSlots.ledger b row) :=
  (same.onCells row.2).guard row.1

omit [FiniteField F] in
private theorem shape (same : Same xs ys) (name : String) (arity : Nat) :
    (∀ i ∈ xs.filter (fun i => i.channel.name == name), i.channel.arity = arity) ↔
    (∀ i ∈ ys.filter (fun i => i.channel.name == name), i.channel.arity = arity) := by
  have iff := iff_of_eq (congrArg (fun zs => ∀ i ∈ zs, i.1 = name → i.2.1 = arity) same)
  simpa only [List.mem_filter, beq_iff_eq, and_imp, List.forall_mem_map, site] using iff

/-- The exact signed mass of each message is invariant at every assignment. -/
theorem Same.balanceOf (same : Same xs ys) (env : Environment F) (name : String) (key : Array F) :
    Clean.balanceOf ((xs.map (AbstractInteraction.eval env)).filter (fun i => i.channel.name == name)) key =
    Clean.balanceOf ((ys.map (AbstractInteraction.eval env)).filter (fun i => i.channel.name == name)) key := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ys = [] := List.map_eq_nil_iff.mp (Eq.symm same)
    rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp [Same] at same
    | cons y ys =>
      obtain ⟨front, rest⟩ := List.cons.inj same
      simp only [site, Prod.mk.injEq] at front
      have msg : (x.eval env).msg = (y.eval env).msg := by
        apply Array.toList_inj.mp
        simp only [AbstractInteraction.eval, Vector.toList_toArray, Vector.toList_map, front.2.2.2.2]
      have sign : (x.eval env).signedMult = (y.eval env).signedMult := by
        simp only [Interaction.signedMult, AbstractInteraction.eval, front.2.2.1, front.2.2.2.1]
      simp only [List.map_cons, List.filter_cons, AbstractInteraction.eval_channel, front.1]
      by_cases select : (y.channel.name == name) = true <;>
        simp only [select, Bool.false_eq_true, ↓reduceIte, balanceOf_cons, msg, sign, ih rest]

/-- Semantic variations in the typed channel are irrelevant to the exact
polynomial equation when the installed occurrences agree. -/
theorem Same.balance {m : Nat} (same : Same xs ys) {a b : RawChannel F}
    (name : a.name = b.name) (arity : a.arity = b.arity) (cells : Vector F m) :
    Balance a xs cells.toArray ↔ Balance b ys cells.toArray := by
  rw [balance_iff, balance_iff, ChannelWiring.forChannel?_iff, ChannelWiring.forChannel?_iff,
    name, arity, shape same]
  simp only [LogUpBalanced, same.balanceOf]

/-- Two physical row circuits can share an installation of gates and ports.
The provider's fixed data are accounted for separately. -/
structure Row (a b : Component F) : Prop where
  width : a.width = b.width
  gates : a.operations.constraints = b.operations.constraints
  sites : Same a.operations.interactions b.operations.interactions

variable {a b : Component F}

theorem Row.refl (a : Component F) : Row a a := ⟨rfl, rfl, rfl⟩

omit [FiniteField F] in
theorem Same.flatMap {α : Type} {f g : α → List (AbstractInteraction F)}
    (xs : List α) (point : ∀ x, Same (f x) (g x)) : Same (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (point x).append ih

private def atSlots (w cap off : Nat) : List (Var (TableSlots.Slot w) F) :=
  let x := varFromOffset (F := F) (TableSlots.Input w cap) off
  (List.finRange cap).map fun i => (x.1[i], x.2[i])

/-- Flagging every physical slot preserves the ordered arithmetic inventory. -/
theorem Row.ledger (same : Row a b) (cap off : Nat) :
    Same (SlotEnsemble.Block.ledger ⟨a, cap, off⟩) (SlotEnsemble.Block.ledger ⟨b, cap, off⟩) := by
  change Same ((atSlots a.width cap off).flatMap (TableSlots.ledger a.operations))
    ((atSlots b.width cap off).flatMap (TableSlots.ledger b.operations))
  rw [same.width]
  exact Same.flatMap _ same.sites.slot

/-- A shared gate list gives identical masked equations on the original field array. -/
theorem Row.gated_iff (same : Row a b) (cap off : Nat) (cells : Array F) :
    Slots.Gated ⟨a, cap, off⟩ cells ↔ Slots.Gated ⟨b, cap, off⟩ cells := by
  let gated (w : Nat) (gates : List (Expression F)) :=
    let x := varFromOffset (F := F) (TableSlots.Input w cap) off
    ∀ i : Fin cap, ∀ e ∈ gates, value cells x.1[i] * value cells (RowConstraints.onRow x.2[i] e) = 0
  change gated a.width a.operations.constraints ↔ gated b.width b.operations.constraints
  rw [same.width, same.gates]

end CleanArkLib.TableSystem.Wiring
