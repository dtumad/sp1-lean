module

public import ToClean.Circuit.ComputableWitnesses

public import Mathlib.Data.List.GetD

public import SP1Clean.Circuits.Gadgets.Mul.Arithmetic
public import SP1Clean.Math.MulCarryChain
public import SP1Clean.Circuits.Gadgets.U16MSB
public import SP1Clean.Circuits.Gadgets.U16toU8Safe
import ToClean.Circuit.WitgenEval

/-! # Multiplication witness construction

The natural-number carry chain constructs the product certificate. Clean witness IR and its
evaluation proofs implement the same assignment for circuit composition and export.
-/

@[expose] public section

open Clean

namespace SP1Clean.MulOperation

open Circuit

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-- Sixteen little-endian operand bytes, with the upper eight filled by the sign byte. -/
def extStream (l0 l1 l2 l3 sgn : ℕ) : ℕ → ℕ := fun i =>
  [l0 % 256, l0 / 256, l1 % 256, l1 / 256, l2 % 256, l2 / 256, l3 % 256, l3 / 256,
   sgn * 255, sgn * 255, sgn * 255, sgn * 255, sgn * 255, sgn * 255, sgn * 255, sgn * 255].getD i 0

/-- Witnessed schoolbook product byte `k` of the sign/zero-extended operands. -/
def schoolProduct (b0 b1 b2 b3 c0 c1 c2 c3 bsgn csgn k : ℕ) : ℕ :=
  MulCarryChain.product (MulCarryChain.cpNat (extStream b0 b1 b2 b3 bsgn) (extStream c0 c1 c2 c3 csgn)) k

/-- Witnessed schoolbook column carry `k`. -/
def schoolCarry (b0 b1 b2 b3 c0 c1 c2 c3 bsgn csgn k : ℕ) : ℕ :=
  MulCarryChain.carry (MulCarryChain.cpNat (extStream b0 b1 b2 b3 bsgn) (extStream c0 c1 c2 c3 csgn)) k

/-- The witness assignment (trace generation), mirroring SP1's `MulOperation::populate`
(`operations/mul.rs:66-162`): the 16 schoolbook product bytes + 16 column carries (with the
sign/zero-extended byte streams), the `U16toU8` low-byte decompositions of `b`/`c`, the three MSB
witnesses, and the two sign-extend selectors. The product and carry bytes depend on the operands and the
signed-variant flags (`is_mulh`/`is_mulhsu`). Only `is_mulw` enables the separate product MSB. The composing chip calls this to fill `cols`; conformance anchors it to SP1's `populate`. -/
def populate (b c : Word (ZMod p)) (is_mulh is_mulhsu is_mulw : ZMod p) :
    Circuits.Types.MulOperation (ZMod p) :=
  let bsgn := (is_mulh.val + is_mulhsu.val) * (b[3].val / 32768 % 2)
  let csgn := is_mulh.val * (c[3].val / 32768 % 2)
  let carry : Vector (ZMod p) 16 := Vector.ofFn (fun k : Fin 16 =>
    ((schoolCarry b[0].val b[1].val b[2].val b[3].val c[0].val c[1].val c[2].val c[3].val
      bsgn csgn k.val : ℕ) : ZMod p))
  let product : Vector (ZMod p) 16 := Vector.ofFn (fun k : Fin 16 =>
    ((schoolProduct b[0].val b[1].val b[2].val b[3].val c[0].val c[1].val c[2].val c[3].val
      bsgn csgn k.val : ℕ) : ZMod p))
  let b_msb := U16MSBOperation.populate_msb b[3]
  let c_msb := U16MSBOperation.populate_msb c[3]
  -- `product_msb` is gated on `is_mulw` (SP1 `mul.rs:80-84`: only the MULW variant fills it, the
  -- low-half high u16 `product[2] + product[3]*256` = `limbs[1]` of the signed low-32 product; else 0).
  { carry := carry, product := product,
    b_lower_byte := U16toU8OperationSafe.populate b, c_lower_byte := U16toU8OperationSafe.populate c,
    b_msb := b_msb, c_msb := c_msb,
    product_msb := ⟨if is_mulw = 1 then U16MSBOperation.populate_msb (product[2] + product[3] * 256)
      else 0⟩,
    b_sign_extend := (is_mulh + is_mulhsu) * b_msb, c_sign_extend := is_mulh * c_msb }

/-! ### Multiplication in Clean's witness language

`cpF` folds the same byte products as the arithmetic sum. The carry chain
fits in 21 bits, so each intermediate fits in the unsigned 64-bit sort.
One builder accepts both direct inputs and the computed words used by division.
-/

/-- The byte cross-product at limb `k` (the `cpNat` twin), as a fold over the same index order. -/
def cpF (bS cS : ℕ → Clean.U64Expr (ZMod p)) (k : ℕ) : Clean.U64Expr (ZMod p) :=
  (List.range (k + 1)).foldr (fun i acc => bS i * cS (k - i) + acc) 0

/-- The accumulated schoolbook chain (the `MulCarryChain.chainM` twin, authoring-time recursion
producing closed terms at each concrete limb). -/
def chainF (bS cS : ℕ → Clean.U64Expr (ZMod p)) : ℕ → Clean.U64Expr (ZMod p)
  | 0 => cpF bS cS 0
  | i + 1 => cpF bS cS (i + 1) + chainF bS cS i / 256

/-- The witnessed carry cell at limb `k`, as IR. -/
def carryF (bS cS : ℕ → Clean.U64Expr (ZMod p)) (k : ℕ) : Clean.FExpr (ZMod p) :=
  (chainF bS cS k / 256).toField

/-- The witnessed product byte at limb `k`, as IR. -/
def productF (bS cS : ℕ → Clean.U64Expr (ZMod p)) (k : ℕ) : Clean.FExpr (ZMod p) :=
  (chainF bS cS k % 256).toField

section EvalLemmas

omit [Fact (2 ^ 24 < p)]

/-- The bounded fold bridge: evaluating the term-level sum fold is the ℕ sum fold, with the
partial-sum bound threaded so every u64 wrap discharges (each term is a byte product `≤ 65025`,
at most sixteen terms). -/
private lemma foldr_eval (ctx : Clean.Ctx (ZMod p)) (l : List ℕ)
    (f : ℕ → Clean.U64Expr (ZMod p)) (g : ℕ → ℕ)
    (hf : ∀ i ∈ l, ((f i).eval ctx).toNat = g i) (hb : ∀ i ∈ l, g i ≤ 65025)
    (hlen : l.length ≤ 16) :
    ((l.foldr (fun i acc => f i + acc) (0 : Clean.U64Expr (ZMod p))).eval ctx).toNat
        = l.foldr (fun i acc => g i + acc) 0 ∧
      l.foldr (fun i acc => g i + acc) 0 ≤ l.length * 65025 := by
  induction l with
  | nil => simp [circuit_norm]
  | cons hd tl ih =>
    obtain ⟨ihEq, ihLe⟩ := ih (fun i hi => hf i (List.mem_cons_of_mem hd hi))
      (fun i hi => hb i (List.mem_cons_of_mem hd hi))
      (le_trans (by simp) hlen)
    have hhd := hf hd (List.mem_cons_self ..)
    have hhdb := hb hd (List.mem_cons_self ..)
    have hlen' : tl.length ≤ 15 := by
      have := hlen
      simp only [List.length_cons] at this
      omega
    constructor
    · have ihEq' := ihEq
      simp only [Clean.U64Expr.add_def] at ihEq'
      simp only [List.foldr_cons, Clean.U64Expr.add_def, Witgen.U64ExprOver.eval,
        UInt64.toNat_add, hhd, ihEq']
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [List.foldr_cons, List.length_cons]
      omega

/-- Additive fold with a nonzero initial value splits off the initial value. -/
private lemma foldr_add_init (g : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    l.foldr (fun i acc => g i + acc) a = l.foldr (fun i acc => g i + acc) 0 + a := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp only [List.foldr_cons, ih]; omega

/-- A `Finset.range` sum is the corresponding `List.range` fold (the bridge between `cpNat`'s
spelling and the term-level fold). -/
private lemma sum_range_eq_foldr (g : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, g i = (List.range n).foldr (fun i acc => g i + acc) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.foldr_append, ih]
    simp only [List.foldr_cons, List.foldr_nil]
    conv_rhs => rw [foldr_add_init]
    omega

/-- Evaluating the convolution twin is `cpNat` at the evaluated streams (for `k < 16`). -/
private lemma cpF_eval (ctx : Clean.Ctx (ZMod p))
    (bS cS : ℕ → Clean.U64Expr (ZMod p)) (bv cv : ℕ → ℕ)
    (hbS : ∀ i : ℕ, ((bS i).eval ctx).toNat = bv i)
    (hcS : ∀ i : ℕ, ((cS i).eval ctx).toNat = cv i)
    (hbb : ∀ i : ℕ, bv i ≤ 255) (hcb : ∀ i : ℕ, cv i ≤ 255) (k : ℕ) (hk : k < 16) :
    ((cpF bS cS k).eval ctx).toNat = MulCarryChain.cpNat bv cv k := by
  have hfold := foldr_eval ctx (List.range (k + 1)) (fun i => bS i * cS (k - i))
    (fun i => bv i * cv (k - i))
    (fun i _ => by
      have hprod : bv i * cv (k - i) ≤ 65025 := Nat.mul_le_mul (hbb i) (hcb (k - i))
      simp only [Witgen.U64ExprOver.eval, UInt64.toNat_mul, hbS i, hcS (k - i)]
      exact Nat.mod_eq_of_lt (by omega))
    (fun i _ => Nat.mul_le_mul (hbb i) (hcb (k - i)))
    (by simp; omega)
  rw [MulCarryChain.cpNat, sum_range_eq_foldr]
  exact hfold.1

/-- The accumulated chain is bounded, needing `cp` bounds only at the limbs it touches (the
convolution grows past limb 15, but the chain never looks there): each step is
`cp + previous/256 ≤ cpBound + (cpBound + 4095)/256 ≤ cpBound + 4095`. -/
private lemma chainM_le (cp : ℕ → ℕ) (n : ℕ)
    (hcp : ∀ i, i ≤ n → cp i ≤ MulCarryChain.cpBound) :
    MulCarryChain.chainM cp n ≤ MulCarryChain.cpBound + 4095 := by
  induction n with
  | zero =>
    have := hcp 0 (le_refl 0)
    simp only [MulCarryChain.chainM, MulCarryChain.cpBound] at this ⊢
    omega
  | succ m ih =>
    have h1 := hcp (m + 1) (le_refl _)
    have h2 := ih fun i hi => hcp i (by omega)
    simp only [MulCarryChain.chainM, MulCarryChain.cpBound] at h1 h2 ⊢
    omega

/-- Evaluating the chain twin is `chainM` at the evaluated streams (induction over the limb; the
chain stays below `2^21`, so no u64 wrap fires). -/
private lemma chainF_eval (ctx : Clean.Ctx (ZMod p))
    (bS cS : ℕ → Clean.U64Expr (ZMod p)) (bv cv : ℕ → ℕ)
    (hbS : ∀ i : ℕ, ((bS i).eval ctx).toNat = bv i)
    (hcS : ∀ i : ℕ, ((cS i).eval ctx).toNat = cv i)
    (hbb : ∀ i : ℕ, bv i ≤ 255) (hcb : ∀ i : ℕ, cv i ≤ 255) :
    ∀ (k : ℕ), k < 16 → ((chainF bS cS k).eval ctx).toNat
      = MulCarryChain.chainM (MulCarryChain.cpNat bv cv) k := by
  have hcp : ∀ i, i ≤ 15 → MulCarryChain.cpNat bv cv i ≤ MulCarryChain.cpBound := fun i hi => by
    have h := MulCarryChain.cpNat_le bv cv i hbb hcb
    have h16 : (i + 1) * 65025 ≤ 16 * 65025 := Nat.mul_le_mul_right _ (by omega)
    simp only [MulCarryChain.cpBound]
    omega
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [chainF, MulCarryChain.chainM]
    exact cpF_eval ctx bS cS bv cv hbS hcS hbb hcb 0 (by omega)
  | succ n ihn =>
    intro hk
    have hcpn := cpF_eval ctx bS cS bv cv hbS hcS hbb hcb (n + 1) hk
    have hprev := ihn (by omega)
    have hchle := chainM_le (MulCarryChain.cpNat bv cv) n fun i hi => hcp i (by omega)
    have hcpb := hcp (n + 1) (by omega)
    simp only [chainF, MulCarryChain.chainM, Clean.U64Expr.add_def,
      Clean.U64Expr.div_def, Witgen.U64ExprOver.eval, UInt64.toNat_add, UInt64.toNat_div,
      UInt64.toNat_ofNat, hcpn, hprev]
    rw [Nat.mod_eq_of_lt (show (256 : ℕ) < 2 ^ 64 by omega)]
    simp only [MulCarryChain.cpBound] at hcpb hchle
    exact Nat.mod_eq_of_lt (by omega)

/-- Evaluating a carry cell is the witnessed `schoolCarry`-shaped cast. -/
private lemma carryF_eval (ctx : Clean.Ctx (ZMod p))
    (bS cS : ℕ → Clean.U64Expr (ZMod p)) (bv cv : ℕ → ℕ)
    (hbS : ∀ i : ℕ, ((bS i).eval ctx).toNat = bv i)
    (hcS : ∀ i : ℕ, ((cS i).eval ctx).toNat = cv i)
    (hbb : ∀ i : ℕ, bv i ≤ 255) (hcb : ∀ i : ℕ, cv i ≤ 255) (k : ℕ) (hk : k < 16) :
    (carryF bS cS k).eval ctx
      = ((MulCarryChain.carry (MulCarryChain.cpNat bv cv) k : ℕ) : ZMod p) := by
  have hch := chainF_eval ctx bS cS bv cv hbS hcS hbb hcb k hk
  simp only [carryF, MulCarryChain.carry, Clean.U64Expr.div_def,
    Witgen.U64ExprOver.toField, Witgen.FExprOver.eval, Witgen.U64ExprOver.eval, UInt64.toNat_div,
    UInt64.toNat_ofNat, hch, FiniteField.fromNat_F]

/-- Evaluating a product cell is the witnessed `schoolProduct`-shaped cast. -/
private lemma productF_eval (ctx : Clean.Ctx (ZMod p))
    (bS cS : ℕ → Clean.U64Expr (ZMod p)) (bv cv : ℕ → ℕ)
    (hbS : ∀ i : ℕ, ((bS i).eval ctx).toNat = bv i)
    (hcS : ∀ i : ℕ, ((cS i).eval ctx).toNat = cv i)
    (hbb : ∀ i : ℕ, bv i ≤ 255) (hcb : ∀ i : ℕ, cv i ≤ 255) (k : ℕ) (hk : k < 16) :
    (productF bS cS k).eval ctx
      = ((MulCarryChain.product (MulCarryChain.cpNat bv cv) k : ℕ) : ZMod p) := by
  have hch := chainF_eval ctx bS cS bv cv hbS hcS hbb hcb k hk
  simp only [productF, MulCarryChain.product, Clean.U64Expr.mod_def,
    Witgen.U64ExprOver.toField, Witgen.FExprOver.eval, Witgen.U64ExprOver.eval, UInt64.toNat_mod,
    UInt64.toNat_ofNat, hch, FiniteField.fromNat_F]

/-- Every entry of the sign/zero-extended byte stream is a byte (given 16-bit limbs and a
binary sign). -/
private lemma extStream_le {l0 l1 l2 l3 sgn : ℕ} (h0 : l0 < 65536) (h1 : l1 < 65536)
    (h2 : l2 < 65536) (h3 : l3 < 65536) (hs : sgn ≤ 1) (i : ℕ) :
    extStream l0 l1 l2 l3 sgn i ≤ 255 := by
  rcases Nat.lt_or_ge i 16 with hlt | hge
  · interval_cases i <;>
      (simp only [extStream, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]
       omega)
  · rw [show extStream l0 l1 l2 l3 sgn i = [l0 % 256, l0 / 256, l1 % 256, l1 / 256, l2 % 256,
        l2 / 256, l3 % 256, l3 / 256, sgn * 255, sgn * 255, sgn * 255, sgn * 255, sgn * 255,
        sgn * 255, sgn * 255, sgn * 255].getD i 0 from rfl, List.getD_eq_default]
    · omega
    · simpa using hge

end EvalLemmas

section Navigators

/-! The per-cell `toElements` projections over an *opaque* struct (the `toElements_result_byte`
technique): destructure, then literal-index `getElem` append/cast chains — never `whnf` through
the `combinedSize'` tower on a compound literal. Cell order: carry 0–15, product 16–31,
`b_lower_byte` 32–35, `c_lower_byte` 36–39, `b_msb` 40, `c_msb` 41, `product_msb` 42,
`b_sign_extend` 43, `c_sign_extend` 44. -/

/-- Cell `k` (`k < 16`) of a flattened `MulOperation` struct is the `k`-th carry. -/
private lemma toElements_cell_carry {F : Type} (s : Circuits.Types.MulOperation F)
    (k : ℕ) (hk : k < 16) :
    (toElements s)[k]'(by have h45 : size Circuits.Types.MulOperation = 45 := rfl; omega)
      = s.carry[k] := by
  obtain ⟨ca, pr, ⟨bl⟩, ⟨cl⟩, bm, cm, ⟨pm⟩, bs, cs⟩ := s
  interval_cases k <;>
    (simp only [circuit_norm, explicit_provable_type, ProvableStruct.toComponents,
    ProvableStruct.componentsToElements]
     exact Vector.getElem_append_left (by decide))

/-- Cell `16 + k` (`k < 16`) is the `k`-th product byte. -/
private lemma toElements_cell_product {F : Type} (s : Circuits.Types.MulOperation F)
    (k : ℕ) (hk : k < 16) :
    (toElements s)[16 + k]'(by have h45 : size Circuits.Types.MulOperation = 45 := rfl; omega)
      = s.product[k] := by
  obtain ⟨ca, pr, ⟨bl⟩, ⟨cl⟩, bm, cm, ⟨pm⟩, bs, cs⟩ := s
  interval_cases k <;>
    (simp only [circuit_norm, explicit_provable_type, ProvableStruct.toComponents,
    ProvableStruct.componentsToElements]
     refine (Vector.getElem_append_right ?_ ?_).trans (Vector.getElem_append_left ?_) <;> decide)

/-- Cell `32 + k` (`k < 4`) is the `k`-th `b` low byte. -/
private lemma toElements_cell_bLower {F : Type} (s : Circuits.Types.MulOperation F)
    (k : ℕ) (hk : k < 4) :
    (toElements s)[32 + k]'(by have h45 : size Circuits.Types.MulOperation = 45 := rfl; omega)
      = s.b_lower_byte.low_bytes[k] := by
  obtain ⟨ca, pr, ⟨bl⟩, ⟨cl⟩, bm, cm, ⟨pm⟩, bs, cs⟩ := s
  interval_cases k <;>
    (simp only [circuit_norm, explicit_provable_type, ProvableStruct.toComponents,
    ProvableStruct.componentsToElements]
     refine (Vector.getElem_append_right ?_ ?_).trans
       ((Vector.getElem_append_right ?_ ?_).trans
         ((Vector.getElem_append_left ?_).trans
           ((Vector.getElem_cast ?_).trans (Vector.getElem_append_left ?_)))) <;> decide)

/-- Cell `36 + k` (`k < 4`) is the `k`-th `c` low byte. -/
private lemma toElements_cell_cLower {F : Type} (s : Circuits.Types.MulOperation F)
    (k : ℕ) (hk : k < 4) :
    (toElements s)[36 + k]'(by have h45 : size Circuits.Types.MulOperation = 45 := rfl; omega)
      = s.c_lower_byte.low_bytes[k] := by
  obtain ⟨ca, pr, ⟨bl⟩, ⟨cl⟩, bm, cm, ⟨pm⟩, bs, cs⟩ := s
  interval_cases k <;>
    (simp only [circuit_norm, explicit_provable_type, ProvableStruct.toComponents,
    ProvableStruct.componentsToElements]
     refine (Vector.getElem_append_right ?_ ?_).trans
       ((Vector.getElem_append_right ?_ ?_).trans
         ((Vector.getElem_append_right ?_ ?_).trans
           ((Vector.getElem_append_left ?_).trans
             ((Vector.getElem_cast ?_).trans (Vector.getElem_append_left ?_))))) <;> decide)

/-- Cell `40` is the `b` MSB. -/
private lemma toElements_cell_bMsb {F : Type} (s : Circuits.Types.MulOperation F) :
    (toElements s)[40]'(by have h45 : size Circuits.Types.MulOperation = 45 := rfl; omega)
      = s.b_msb := by
  obtain ⟨ca, pr, ⟨bl⟩, ⟨cl⟩, bm, cm, ⟨pm⟩, bs, cs⟩ := s
  simp only [circuit_norm, explicit_provable_type, ProvableStruct.toComponents,
    ProvableStruct.componentsToElements]
  refine (Vector.getElem_append_right ?_ ?_).trans
    ((Vector.getElem_append_right ?_ ?_).trans
      ((Vector.getElem_append_right ?_ ?_).trans
        ((Vector.getElem_append_right ?_ ?_).trans
          (Vector.getElem_append_left ?_)))) <;> decide

/-- Cell `41` is the `c` MSB. -/
private lemma toElements_cell_cMsb {F : Type} (s : Circuits.Types.MulOperation F) :
    (toElements s)[41]'(by have h45 : size Circuits.Types.MulOperation = 45 := rfl; omega)
      = s.c_msb := by
  obtain ⟨ca, pr, ⟨bl⟩, ⟨cl⟩, bm, cm, ⟨pm⟩, bs, cs⟩ := s
  simp only [circuit_norm, explicit_provable_type, ProvableStruct.toComponents,
    ProvableStruct.componentsToElements]
  refine (Vector.getElem_append_right ?_ ?_).trans
    ((Vector.getElem_append_right ?_ ?_).trans
      ((Vector.getElem_append_right ?_ ?_).trans
        ((Vector.getElem_append_right ?_ ?_).trans
          ((Vector.getElem_append_right ?_ ?_).trans
            (Vector.getElem_append_left ?_))))) <;> decide

/-- Cell `42` is the gated product MSB. -/
private lemma toElements_cell_productMsb {F : Type} (s : Circuits.Types.MulOperation F) :
    (toElements s)[42]'(by have h45 : size Circuits.Types.MulOperation = 45 := rfl; omega)
      = s.product_msb.msb := by
  obtain ⟨ca, pr, ⟨bl⟩, ⟨cl⟩, bm, cm, ⟨pm⟩, bs, cs⟩ := s
  simp only [circuit_norm, explicit_provable_type, ProvableStruct.toComponents,
    ProvableStruct.componentsToElements]
  refine (Vector.getElem_append_right ?_ ?_).trans
    ((Vector.getElem_append_right ?_ ?_).trans
      ((Vector.getElem_append_right ?_ ?_).trans
        ((Vector.getElem_append_right ?_ ?_).trans
          ((Vector.getElem_append_right ?_ ?_).trans
            ((Vector.getElem_append_right ?_ ?_).trans
              ((Vector.getElem_append_left ?_).trans
                ((Vector.getElem_cast ?_).trans (Vector.getElem_append_left ?_)))))))) <;> decide

/-- Cell `43` is the `b` sign-extend selector. -/
private lemma toElements_cell_bSignExtend {F : Type} (s : Circuits.Types.MulOperation F) :
    (toElements s)[43]'(by have h45 : size Circuits.Types.MulOperation = 45 := rfl; omega)
      = s.b_sign_extend := by
  obtain ⟨ca, pr, ⟨bl⟩, ⟨cl⟩, bm, cm, ⟨pm⟩, bs, cs⟩ := s
  simp only [circuit_norm, explicit_provable_type, ProvableStruct.toComponents,
    ProvableStruct.componentsToElements]
  refine (Vector.getElem_append_right ?_ ?_).trans
    ((Vector.getElem_append_right ?_ ?_).trans
      ((Vector.getElem_append_right ?_ ?_).trans
        ((Vector.getElem_append_right ?_ ?_).trans
          ((Vector.getElem_append_right ?_ ?_).trans
            ((Vector.getElem_append_right ?_ ?_).trans
              ((Vector.getElem_append_right ?_ ?_).trans
                (Vector.getElem_append_left ?_))))))) <;> decide

/-- Cell `44` is the `c` sign-extend selector. -/
private lemma toElements_cell_cSignExtend {F : Type} (s : Circuits.Types.MulOperation F) :
    (toElements s)[44]'(by have h45 : size Circuits.Types.MulOperation = 45 := rfl; omega)
      = s.c_sign_extend := by
  obtain ⟨ca, pr, ⟨bl⟩, ⟨cl⟩, bm, cm, ⟨pm⟩, bs, cs⟩ := s
  simp only [circuit_norm, explicit_provable_type, ProvableStruct.toComponents,
    ProvableStruct.componentsToElements]
  refine (Vector.getElem_append_right ?_ ?_).trans
    ((Vector.getElem_append_right ?_ ?_).trans
      ((Vector.getElem_append_right ?_ ?_).trans
        ((Vector.getElem_append_right ?_ ?_).trans
          ((Vector.getElem_append_right ?_ ?_).trans
            ((Vector.getElem_append_right ?_ ?_).trans
              ((Vector.getElem_append_right ?_ ?_).trans
                ((Vector.getElem_append_right ?_ ?_).trans
                  (Vector.getElem_append_left ?_)))))))) <;> decide

/-- A relation on corresponding columns holds at every flattened cell. This gives
the witness evaluator and the two-context congruence proof the same layout argument,
without unfolding concrete byte streams at the sixteen product and carry indices. -/
private lemma toElements_rel {A B : Type} (s : Circuits.Types.MulOperation A)
    (t : Circuits.Types.MulOperation B) (R : A → B → Prop)
    (carry : ∀ (k : ℕ) (_ : k < 16), R s.carry[k] t.carry[k])
    (product : ∀ (k : ℕ) (_ : k < 16), R s.product[k] t.product[k])
    (bLow : ∀ (k : ℕ) (_ : k < 4), R s.b_lower_byte.low_bytes[k] t.b_lower_byte.low_bytes[k])
    (cLow : ∀ (k : ℕ) (_ : k < 4), R s.c_lower_byte.low_bytes[k] t.c_lower_byte.low_bytes[k])
    (bMsb : R s.b_msb t.b_msb) (cMsb : R s.c_msb t.c_msb)
    (pMsb : R s.product_msb.msb t.product_msb.msb)
    (bSign : R s.b_sign_extend t.b_sign_extend) (cSign : R s.c_sign_extend t.c_sign_extend)
    (i : ℕ) (hi : i < size Circuits.Types.MulOperation) :
    R (toElements s)[i] (toElements t)[i] := by
  have hi45 : i < 45 := hi
  rcases Nat.lt_or_ge i 16 with h16 | h16
  · rw [toElements_cell_carry s i h16, toElements_cell_carry t i h16]
    exact carry i h16
  rcases Nat.lt_or_ge i 32 with h32 | h32
  · obtain ⟨k, rfl⟩ : ∃ k, i = 16 + k := ⟨i - 16, by omega⟩
    have hk : k < 16 := by omega
    rw [toElements_cell_product s k hk, toElements_cell_product t k hk]
    exact product k hk
  rcases Nat.lt_or_ge i 36 with h36 | h36
  · obtain ⟨k, rfl⟩ : ∃ k, i = 32 + k := ⟨i - 32, by omega⟩
    have hk : k < 4 := by omega
    rw [toElements_cell_bLower s k hk, toElements_cell_bLower t k hk]
    exact bLow k hk
  rcases Nat.lt_or_ge i 40 with h40 | h40
  · obtain ⟨k, rfl⟩ : ∃ k, i = 36 + k := ⟨i - 36, by omega⟩
    have hk : k < 4 := by omega
    rw [toElements_cell_cLower s k hk, toElements_cell_cLower t k hk]
    exact cLow k hk
  interval_cases i
  · rw [toElements_cell_bMsb, toElements_cell_bMsb]
    exact bMsb
  · rw [toElements_cell_cMsb, toElements_cell_cMsb]
    exact cMsb
  · rw [toElements_cell_productMsb, toElements_cell_productMsb]
    exact pMsb
  · rw [toElements_cell_bSignExtend, toElements_cell_bSignExtend]
    exact bSign
  · rw [toElements_cell_cSignExtend, toElements_cell_cSignExtend]
    exact cSign

end Navigators

section CongrLemmas

omit [Fact (2 ^ 24 < p)]

/-- Congruence for the additive byte-product fold. -/
private lemma foldr_congr (ctx ctx' : Clean.Ctx (ZMod p)) (l : List ℕ)
    (f : ℕ → Clean.U64Expr (ZMod p))
    {f' : ℕ → Clean.U64Expr (ZMod p)}
    (hf : ∀ i ∈ l, (f i).eval ctx = (f' i).eval ctx') :
    ((l.foldr (fun i acc => f i + acc) 0).eval ctx)
      = ((l.foldr (fun i acc => f' i + acc) 0).eval ctx') := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ih' := ih fun i hi => hf i (List.mem_cons_of_mem _ hi)
    simp only [Clean.U64Expr.add_def] at ih'
    simp only [List.foldr_cons, Clean.U64Expr.add_def, Witgen.U64ExprOver.eval,
      hf a (List.mem_cons_self ..), ih']

/-- Congruence for the byte cross-product. -/
private lemma cpF_congr (ctx ctx' : Clean.Ctx (ZMod p))
    (bS cS : ℕ → Clean.U64Expr (ZMod p))
    {bS' cS' : ℕ → Clean.U64Expr (ZMod p)}
    (hbS : ∀ i : ℕ, (bS i).eval ctx = (bS' i).eval ctx')
    (hcS : ∀ i : ℕ, (cS i).eval ctx = (cS' i).eval ctx') (k : ℕ) :
    (cpF bS cS k).eval ctx = (cpF bS' cS' k).eval ctx' := by
  simp only [cpF]
  exact foldr_congr ctx ctx' _ _ fun i _ => by
    simp only [Witgen.U64ExprOver.eval, hbS i, hcS (k - i)]

/-- Congruence for the accumulated chain. -/
private lemma chainF_congr (ctx ctx' : Clean.Ctx (ZMod p))
    (bS cS : ℕ → Clean.U64Expr (ZMod p))
    {bS' cS' : ℕ → Clean.U64Expr (ZMod p)}
    (hbS : ∀ i : ℕ, (bS i).eval ctx = (bS' i).eval ctx')
    (hcS : ∀ i : ℕ, (cS i).eval ctx = (cS' i).eval ctx') (k : ℕ) :
    (chainF bS cS k).eval ctx = (chainF bS' cS' k).eval ctx' := by
  induction k with
  | zero => exact cpF_congr ctx ctx' bS cS hbS hcS 0
  | succ n ih =>
    simp only [chainF, Clean.U64Expr.add_def, Clean.U64Expr.div_def, Witgen.U64ExprOver.eval,
      cpF_congr ctx ctx' bS cS hbS hcS (n + 1), ih]

/-- Congruence for a carry cell. -/
private lemma carryF_congr (ctx ctx' : Clean.Ctx (ZMod p))
    (bS cS : ℕ → Clean.U64Expr (ZMod p))
    {bS' cS' : ℕ → Clean.U64Expr (ZMod p)}
    (hbS : ∀ i : ℕ, (bS i).eval ctx = (bS' i).eval ctx')
    (hcS : ∀ i : ℕ, (cS i).eval ctx = (cS' i).eval ctx') (k : ℕ) :
    (carryF bS cS k).eval ctx = (carryF bS' cS' k).eval ctx' := by
  simp only [carryF, Witgen.U64ExprOver.toField, Witgen.FExprOver.eval, Clean.U64Expr.div_def,
    Witgen.U64ExprOver.eval, chainF_congr ctx ctx' bS cS hbS hcS k]

/-- Congruence for a product cell. -/
private lemma productF_congr (ctx ctx' : Clean.Ctx (ZMod p))
    (bS cS : ℕ → Clean.U64Expr (ZMod p))
    {bS' cS' : ℕ → Clean.U64Expr (ZMod p)}
    (hbS : ∀ i : ℕ, (bS i).eval ctx = (bS' i).eval ctx')
    (hcS : ∀ i : ℕ, (cS i).eval ctx = (cS' i).eval ctx') (k : ℕ) :
    (productF bS cS k).eval ctx = (productF bS' cS' k).eval ctx' := by
  simp only [productF, Witgen.U64ExprOver.toField, Witgen.FExprOver.eval, Clean.U64Expr.mod_def,
    Witgen.U64ExprOver.eval, chainF_congr ctx ctx' bS cS hbS hcS k]

end CongrLemmas

section StructFW

/-- The 16-entry sign/zero-extended byte stream of a word, as u64-sorted IR (the `extStream`
twin): eight operand bytes (`lᵢ % 256`, `lᵢ / 256`) then eight sign-fill bytes (`sgn · 255`). -/
def streamFW (w : Vector (Clean.FExpr (ZMod p)) 4) (sgn : Clean.U64Expr (ZMod p)) (i : ℕ) :
    Clean.U64Expr (ZMod p) :=
  [w[0].val % 256, w[0].val / 256, w[1].val % 256, w[1].val / 256,
   w[2].val % 256, w[2].val / 256, w[3].val % 256, w[3].val / 256,
   sgn * 255, sgn * 255, sgn * 255, sgn * 255,
   sgn * 255, sgn * 255, sgn * 255, sgn * 255].getD i 0

/-- The `b`-operand sign selector (`(is_mulh.val + is_mulhsu.val) · msb`), u64-sorted. -/
def bsgnFW (is_mulh is_mulhsu b3 : Clean.FExpr (ZMod p)) : Clean.U64Expr (ZMod p) :=
  (Clean.U64Expr.val is_mulh + Clean.U64Expr.val is_mulhsu)
    * (Clean.U64Expr.val b3 / 32768 % 2)

/-- The `c`-operand sign selector (`is_mulh.val · msb`), u64-sorted. -/
def csgnFW (is_mulh c3 : Clean.FExpr (ZMod p)) : Clean.U64Expr (ZMod p) :=
  Clean.U64Expr.val is_mulh * (Clean.U64Expr.val c3 / 32768 % 2)

/-- The multiplication witness for arbitrary computed operands and selectors. -/
def populateFEW (b c : Vector (Clean.FExpr (ZMod p)) 4) (is_mulh is_mulhsu is_mulw : Clean.FExpr (ZMod p)) :
    Circuits.Types.MulOperation (Clean.FExpr (ZMod p)) :=
  let bS := streamFW b (bsgnFW is_mulh is_mulhsu b[3])
  let cS := streamFW c (csgnFW is_mulh c[3])
  { carry := Vector.ofFn fun k : Fin 16 => carryF bS cS k.val,
    product := Vector.ofFn fun k : Fin 16 => productF bS cS k.val,
    b_lower_byte := ⟨#v[(b[0].val % 256).toField, (b[1].val % 256).toField,
                        (b[2].val % 256).toField, (b[3].val % 256).toField]⟩,
    c_lower_byte := ⟨#v[(c[0].val % 256).toField, (c[1].val % 256).toField,
                        (c[2].val % 256).toField, (c[3].val % 256).toField]⟩,
    b_msb := U16MSBOperation.populate_msbF b[3],
    c_msb := U16MSBOperation.populate_msbF c[3],
    product_msb := ⟨.ite (is_mulw =? (1 : ZMod p))
      (U16MSBOperation.populate_msbF
        (productF bS cS 2 + productF bS cS 3 * (256 : Clean.FExpr (ZMod p))))
      0⟩,
    b_sign_extend := (is_mulh + is_mulhsu) * U16MSBOperation.populate_msbF b[3],
    c_sign_extend := is_mulh * U16MSBOperation.populate_msbF c[3] }

omit [Fact (2 ^ 24 < p)] in
/-- Evaluating the stream twin is `extStream` at the evaluated limbs (per index; indices past the
sixteen entries default to `0` on both sides). The limb bounds keep the u64-sorted `val`s from
wrapping, and `sgn ≤ 1` keeps the sign-fill bytes at `≤ 255`. -/
private lemma streamFW_eval (ctx : Clean.Ctx (ZMod p))
    (w : Vector (Clean.FExpr (ZMod p)) 4) (sgn : Clean.U64Expr (ZMod p)) (vw : Word (ZMod p))
    (sgnv : ℕ)
    (hW : ∀ (i : ℕ) (_ : i < 4), Witgen.FExprOver.eval ctx w[i] = vw[i])
    (hU : ∀ (i : ℕ) (_ : i < 4), vw[i].val < 2 ^ 16)
    (hsgn : ((sgn.eval ctx)).toNat = sgnv) (hs1 : sgnv ≤ 1) :
    ∀ i : ℕ, ((streamFW w sgn i).eval ctx).toNat
      = extStream vw[0].val vw[1].val vw[2].val vw[3].val sgnv i := by
  have h0 := hW 0 (by omega); have h1 := hW 1 (by omega)
  have h2 := hW 2 (by omega); have h3 := hW 3 (by omega)
  have u0 := hU 0 (by omega); have u1 := hU 1 (by omega)
  have u2 := hU 2 (by omega); have u3 := hU 3 (by omega)
  intro i
  rcases Nat.lt_or_ge i 16 with hlt | hge
  · interval_cases i <;>
      simp only [streamFW, extStream, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, circuit_norm, h0, h1, h2, h3, hsgn]
  · have hs : streamFW w sgn i = 0 := by
      simp only [streamFW]
      rw [List.getD_eq_default]
      simp
      omega
    have he : extStream vw[0].val vw[1].val vw[2].val vw[3].val sgnv i = 0 := by
      simp only [extStream]
      rw [List.getD_eq_default]
      simp
      omega
    rw [hs, he]
    simp [circuit_norm]

omit [Fact (2 ^ 24 < p)] in
/-- Evaluating the `b` sign selector is `populate`'s `bsgn` (the flag binarities keep the u64
`val`s from wrapping and give `bsgn ≤ 1`; the limb bound feeds the msb split). -/
private lemma bsgnFW_eval (ctx : Clean.Ctx (ZMod p)) (is_mulh is_mulhsu b3 : Clean.FExpr (ZMod p))
    (vh vhsu v3 : ZMod p)
    (hh : Witgen.FExprOver.eval ctx is_mulh = vh)
    (hhsu : Witgen.FExprOver.eval ctx is_mulhsu = vhsu)
    (h3 : Witgen.FExprOver.eval ctx b3 = v3)
    (hhb : vh = 0 ∨ vh = 1) (hhsub : vhsu = 0 ∨ vhsu = 1) (h3b : v3.val < 65536) :
    ((bsgnFW is_mulh is_mulhsu b3).eval ctx).toNat
      = (vh.val + vhsu.val) * (v3.val / 32768 % 2) := by
  have hh1 : vh.val ≤ 1 := by
    rcases hhb with h | h <;> subst h
    · simp
    · rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_le _ _
  have hhsu1 : vhsu.val ≤ 1 := by
    rcases hhsub with h | h <;> subst h
    · simp
    · rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_le _ _
  simp only [bsgnFW, Clean.U64Expr.add_def, Clean.U64Expr.mul_def,
    Clean.U64Expr.div_def, Clean.U64Expr.mod_def, Witgen.U64ExprOver.eval,
    UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat, hh, hhsu, h3, FiniteField.val_F]
  have e1 : vh.val % 2 ^ 64 = vh.val := Nat.mod_eq_of_lt (by omega)
  have e2 : vhsu.val % 2 ^ 64 = vhsu.val := Nat.mod_eq_of_lt (by omega)
  have e3 : v3.val % 2 ^ 64 = v3.val := Nat.mod_eq_of_lt (by omega)
  have e4 : (32768 : ℕ) % 2 ^ 64 = 32768 := Nat.mod_eq_of_lt (by norm_num)
  have e5 : (2 : ℕ) % 2 ^ 64 = 2 := Nat.mod_eq_of_lt (by norm_num)
  rw [e1, e2, e3, e4, e5, Nat.mod_eq_of_lt (show vh.val + vhsu.val < 2 ^ 64 by omega)]
  have hm : v3.val / 32768 % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  exact Nat.mod_eq_of_lt (by
    have := Nat.mul_le_mul (show vh.val + vhsu.val ≤ 2 by omega) hm
    omega)

omit [Fact (2 ^ 24 < p)] in
/-- Evaluating the `c` sign selector is `populate`'s `csgn`. -/
private lemma csgnFW_eval (ctx : Clean.Ctx (ZMod p)) (is_mulh c3 : Clean.FExpr (ZMod p))
    (vh v3 : ZMod p)
    (hh : Witgen.FExprOver.eval ctx is_mulh = vh)
    (h3 : Witgen.FExprOver.eval ctx c3 = v3)
    (hhb : vh = 0 ∨ vh = 1) (h3b : v3.val < 65536) :
    ((csgnFW is_mulh c3).eval ctx).toNat = vh.val * (v3.val / 32768 % 2) := by
  have hh1 : vh.val ≤ 1 := by
    rcases hhb with h | h <;> subst h
    · simp
    · rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_le _ _
  simp only [csgnFW, Clean.U64Expr.mul_def,
    Clean.U64Expr.div_def, Clean.U64Expr.mod_def, Witgen.U64ExprOver.eval,
    UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat, hh, h3, FiniteField.val_F]
  have e1 : vh.val % 2 ^ 64 = vh.val := Nat.mod_eq_of_lt (by omega)
  have e3 : v3.val % 2 ^ 64 = v3.val := Nat.mod_eq_of_lt (by omega)
  have e4 : (32768 : ℕ) % 2 ^ 64 = 32768 := Nat.mod_eq_of_lt (by norm_num)
  have e5 : (2 : ℕ) % 2 ^ 64 = 2 := Nat.mod_eq_of_lt (by norm_num)
  rw [e1, e3, e4, e5]
  have hm : v3.val / 32768 % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  exact Nat.mod_eq_of_lt (by
    have := Nat.mul_le_mul hh1 hm
    omega)

omit [Fact (2 ^ 24 < p)] in
/-- Evaluating a low-byte cell (`(e.val % 256).toField`) is the witnessed byte cast. -/
private lemma lowByteFW_eval (env : ProverEnvironment (ZMod p))
    (e : Clean.FExpr (ZMod p)) (v : ZMod p)
    (he : Witgen.FExprOver.eval { env := env } e = v) (hv : v.val < 2 ^ 16) :
    Witgen.FExprOver.eval { env := env } ((e.val % 256).toField) = ((v.val % 256 : ℕ) : ZMod p) := by
  simp only [circuit_norm, he]

/-- Product bytes two and three form the limb whose sign bit MULW needs.
Establish its range before evaluating the high-bit expression. -/
private lemma productMsb_eval (ctx : Clean.Ctx (ZMod p)) {x y : Clean.FExpr (ZMod p)}
    {a b : ℕ} (hx : x.eval ctx = (a : ZMod p)) (hy : y.eval ctx = (b : ZMod p))
    (ha : a < 256) (hb : b < 256) :
    (U16MSBOperation.populate_msbF (x + y * (256 : Clean.FExpr (ZMod p)))).eval ctx =
      U16MSBOperation.populate_msb ((a : ZMod p) + (b : ZMod p) * 256) := by
  have hp : 2 ^ 24 < p := Fact.out
  have lo : (a : ZMod p).val < 256 := by
    rw [ZMod.val_natCast_of_lt (show a < p by omega)]
    exact ha
  have hi : (b : ZMod p).val < 256 := by
    rw [ZMod.val_natCast_of_lt (show b < p by omega)]
    exact hb
  have eval : (x + y * (256 : Clean.FExpr (ZMod p))).eval ctx =
      (a : ZMod p) + (b : ZMod p) * 256 := by
    simp only [circuit_norm, hx, hy]
  rw [U16MSBOperation.populate_msbF_eval ctx _ (by
    rw [eval, byte_compose_val lo hi rfl]
    omega), eval]

/-- Whole-struct evaluation: the witness IR evaluates to `populate` (with the evaluated words and
flags abstracted). The `isU64` bounds keep the u64-sorted byte streams from wrapping; the flag
binarities plus the one-hot sum bound keep the sign selectors binary (SP1's `is_mulh`/`is_mulhsu`
are mutually exclusive opcode flags). -/
theorem populateFEW_eval (env : ProverEnvironment (ZMod p))
    (b c : Vector (Clean.FExpr (ZMod p)) 4) (is_mulh is_mulhsu is_mulw : Clean.FExpr (ZMod p))
    (vb vc : Word (ZMod p)) (vh vhsu vw : ZMod p)
    (hvb : #v[Witgen.FExprOver.eval { env := env } b[0], Witgen.FExprOver.eval { env := env } b[1],
              Witgen.FExprOver.eval { env := env } b[2], Witgen.FExprOver.eval { env := env } b[3]] = vb)
    (hvc : #v[Witgen.FExprOver.eval { env := env } c[0], Witgen.FExprOver.eval { env := env } c[1],
              Witgen.FExprOver.eval { env := env } c[2], Witgen.FExprOver.eval { env := env } c[3]] = vc)
    (hh : Witgen.FExprOver.eval { env := env } is_mulh = vh)
    (hhsu : Witgen.FExprOver.eval { env := env } is_mulhsu = vhsu)
    (hw : Witgen.FExprOver.eval { env := env } is_mulw = vw)
    (hb : vb.isU64) (hc : vc.isU64)
    (hhb : vh = 0 ∨ vh = 1) (hhsub : vhsu = 0 ∨ vhsu = 1)
    (hsum : vh.val + vhsu.val ≤ 1) :
    Witgen.eval { env := env } (populateFEW b c is_mulh is_mulhsu is_mulw)
      = populate vb vc vh vhsu vw := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := Word.lt_cases_of_isU64 hb
  obtain ⟨hc0, hc1, hc2, hc3⟩ := Word.lt_cases_of_isU64 hc
  have hB : ∀ (i : ℕ) (h : i < 4), Witgen.FExprOver.eval { env := env } b[i] = vb[i] := by
    intro i h; rw [← hvb]; interval_cases i <;> simp
  have hC : ∀ (i : ℕ) (h : i < 4), Witgen.FExprOver.eval { env := env } c[i] = vc[i] := by
    intro i h; rw [← hvc]; interval_cases i <;> simp
  have hbU : ∀ (i : ℕ) (_ : i < 4), vb[i].val < 2 ^ 16 := by
    intro i hi; interval_cases i; exacts [hb0, hb1, hb2, hb3]
  have hcU : ∀ (i : ℕ) (_ : i < 4), vc[i].val < 2 ^ 16 := by
    intro i hi; interval_cases i; exacts [hc0, hc1, hc2, hc3]
  -- the two sign-selector values and their binarity
  have hbsgn := bsgnFW_eval { env := env } is_mulh is_mulhsu b[3] vh vhsu vb[3]
    hh hhsu (hB 3 (by omega)) hhb hhsub hb3
  have hcsgn := csgnFW_eval { env := env } is_mulh c[3] vh vc[3]
    hh (hC 3 (by omega)) hhb hc3
  have hbsgnb : ((vh.val + vhsu.val) * (vb[3].val / 32768 % 2)) ≤ 1 := by
    have hm : vb[3].val / 32768 % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    simpa using Nat.mul_le_mul hsum hm
  have hcsgnb : (vh.val * (vc[3].val / 32768 % 2)) ≤ 1 := by
    have hm : vc[3].val / 32768 % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have h1 : vh.val ≤ 1 := le_trans (Nat.le_add_right _ _) hsum
    simpa using Nat.mul_le_mul h1 hm
  -- the evaluated byte streams and their byte bounds
  have hbS := streamFW_eval { env := env } b (bsgnFW is_mulh is_mulhsu b[3]) vb
    ((vh.val + vhsu.val) * (vb[3].val / 32768 % 2)) hB hbU hbsgn hbsgnb
  have hcS := streamFW_eval { env := env } c (csgnFW is_mulh c[3]) vc
    (vh.val * (vc[3].val / 32768 % 2)) hC hcU hcsgn hcsgnb
  have hbb := extStream_le hb0 hb1 hb2 hb3 hbsgnb
  have hcb := extStream_le hc0 hc1 hc2 hc3 hcsgnb
  have hcar := carryF_eval { env := env } _ _ _ _ hbS hcS hbb hcb
  have hprod := productF_eval { env := env } _ _ _ _ hbS hcS hbb hcb
  have hexprB3 := hB 3 (by decide)
  have hexprC3 := hC 3 (by decide)
  have hbmsb : Witgen.FExprOver.eval { env := env } (U16MSBOperation.populate_msbF b[3])
      = U16MSBOperation.populate_msb vb[3] := by
    rw [U16MSBOperation.populate_msbF_eval { env := env } _ (by rw [hexprB3]; exact hb3),
      hexprB3]
  have hcmsb : Witgen.FExprOver.eval { env := env } (U16MSBOperation.populate_msbF c[3])
      = U16MSBOperation.populate_msb vc[3] := by
    rw [U16MSBOperation.populate_msbF_eval { env := env } _ (by rw [hexprC3]; exact hc3),
      hexprC3]
  have hbse : Witgen.FExprOver.eval { env := env }
      ((is_mulh + is_mulhsu)
        * U16MSBOperation.populate_msbF b[3])
      = (vh + vhsu) * U16MSBOperation.populate_msb vb[3] := by
    simp only [circuit_norm, hh, hhsu, hbmsb]
  have hcse : Witgen.FExprOver.eval { env := env }
      (is_mulh * U16MSBOperation.populate_msbF c[3])
      = vh * U16MSBOperation.populate_msb vc[3] := by
    simp only [circuit_norm, hh, hcmsb]
  refine (ProvableType.ext_iff _ _).mpr fun i hi => ?_
  rw [← Witgen.getElem_eval_toElements]
  refine toElements_rel (populateFEW b c is_mulh is_mulhsu is_mulw) (populate vb vc vh vhsu vw)
    (fun e v => Witgen.FExprOver.eval { env := env } e = v)
    ?_ ?_ ?_ ?_ hbmsb hcmsb ?_ hbse hcse i hi
  · intro k hk
    simp only [populateFEW, populate, Vector.getElem_ofFn]
    exact hcar k hk
  · intro k hk
    simp only [populateFEW, populate, Vector.getElem_ofFn]
    exact hprod k hk
  · intro k hk
    interval_cases k
    exacts [lowByteFW_eval env _ _ (hB 0 (by decide)) hb0,
      lowByteFW_eval env _ _ (hB 1 (by decide)) hb1,
      lowByteFW_eval env _ _ (hB 2 (by decide)) hb2,
      lowByteFW_eval env _ _ (hB 3 (by decide)) hb3]
  · intro k hk
    interval_cases k
    exacts [lowByteFW_eval env _ _ (hC 0 (by decide)) hc0,
      lowByteFW_eval env _ _ (hC 1 (by decide)) hc1,
      lowByteFW_eval env _ _ (hC 2 (by decide)) hc2,
      lowByteFW_eval env _ _ (hC 3 (by decide)) hc3]
  · by_cases hvw : vw = 1
    · simp [populateFEW, populate, circuit_norm, Vector.getElem_ofFn, hw, hvw]
      exact productMsb_eval { env := env } (hprod 2 (by decide)) (hprod 3 (by decide))
        (MulCarryChain.product_lt _ _) (MulCarryChain.product_lt _ _)
    · simp [populateFEW, populate, circuit_norm, hw, hvw]

omit [Fact (2 ^ 24 < p)] in
/-- Operand equality in two witness contexts transports multiplication payloads, including
contexts whose local variables name shared intermediate values. No range bounds are needed. -/
theorem populateFEW_congr (ctx ctx' : Clean.Ctx (ZMod p))
    (b c : Vector (Clean.FExpr (ZMod p)) 4)
    (is_mulh is_mulhsu is_mulw : Clean.FExpr (ZMod p))
    {b' c' : Vector (Clean.FExpr (ZMod p)) 4}
    {is_mulh' is_mulhsu' is_mulw' : Clean.FExpr (ZMod p)}
    (hB : ∀ (i : ℕ) (_ : i < 4), b[i].eval ctx = b'[i].eval ctx')
    (hC : ∀ (i : ℕ) (_ : i < 4), c[i].eval ctx = c'[i].eval ctx')
    (hH : is_mulh.eval ctx = is_mulh'.eval ctx')
    (hHSU : is_mulhsu.eval ctx = is_mulhsu'.eval ctx')
    (hW : is_mulw.eval ctx = is_mulw'.eval ctx') :
    Witgen.eval ctx (populateFEW b c is_mulh is_mulhsu is_mulw)
      = Witgen.eval ctx' (populateFEW b' c' is_mulh' is_mulhsu' is_mulw') := by
  have hbsgn : (bsgnFW is_mulh is_mulhsu b[3]).eval ctx
      = (bsgnFW is_mulh' is_mulhsu' b'[3]).eval ctx' := by
    simp only [bsgnFW, circuit_norm, -Witgen.u64Wrap, hH, hHSU, hB 3 (by omega)]
  have hcsgn : (csgnFW is_mulh c[3]).eval ctx
      = (csgnFW is_mulh' c'[3]).eval ctx' := by
    simp only [csgnFW, circuit_norm, -Witgen.u64Wrap, hH, hC 3 (by omega)]
  have stream_congr (w w' : Vector (Clean.FExpr (ZMod p)) 4)
      (sgn sgn' : Clean.U64Expr (ZMod p))
      (hw : ∀ (i : ℕ) (_ : i < 4), w[i].eval ctx = w'[i].eval ctx')
      (hs : sgn.eval ctx = sgn'.eval ctx') (i : ℕ) :
      (streamFW w sgn i).eval ctx = (streamFW w' sgn' i).eval ctx' := by
    rcases Nat.lt_or_ge i 16 with hi | hi
    · interval_cases i <;>
        simp only [streamFW, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, circuit_norm, -Witgen.u64Wrap,
          hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega), hs]
    · have hz (v : Vector (Clean.FExpr (ZMod p)) 4) (s : Clean.U64Expr (ZMod p)) :
          streamFW v s i = 0 := by
        simp only [streamFW]
        rw [List.getD_eq_default]
        simp
        omega
      rw [hz, hz]
      rfl
  have hbS := stream_congr b b' _ _ hB hbsgn
  have hcS := stream_congr c c' _ _ hC hcsgn
  have hcar := carryF_congr ctx ctx' _ _ hbS hcS
  have hprod := productF_congr ctx ctx' _ _ hbS hcS
  refine (ProvableType.ext_iff _ _).mpr fun i hi => ?_
  rw [← Witgen.getElem_eval_toElements, ← Witgen.getElem_eval_toElements]
  refine toElements_rel (populateFEW b c is_mulh is_mulhsu is_mulw)
    (populateFEW b' c' is_mulh' is_mulhsu' is_mulw')
    (fun e e' => e.eval ctx = e'.eval ctx') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i hi
  · intro k hk
    simp only [populateFEW, Vector.getElem_ofFn]
    exact hcar k
  · intro k hk
    simp only [populateFEW, Vector.getElem_ofFn]
    exact hprod k
  · intro k hk
    interval_cases k <;> simp only [populateFEW, circuit_norm, -Witgen.u64Wrap, hB]
  · intro k hk
    interval_cases k <;> simp only [populateFEW, circuit_norm, -Witgen.u64Wrap, hC]
  · simp only [populateFEW, U16MSBOperation.populate_msbF, circuit_norm, -Witgen.u64Wrap, hB]
  · simp only [populateFEW, U16MSBOperation.populate_msbF, circuit_norm, -Witgen.u64Wrap, hC]
  · simp only [populateFEW, U16MSBOperation.populate_msbF, circuit_norm, -Witgen.u64Wrap, hW, hprod]
  · simp only [populateFEW, U16MSBOperation.populate_msbF, circuit_norm, -Witgen.u64Wrap, hH, hHSU, hB]
  · simp only [populateFEW, U16MSBOperation.populate_msbF, circuit_norm, -Witgen.u64Wrap, hH, hC]

end StructFW

/-! ### Direct circuit inputs -/

/-- Inject four input expressions into the same typed computation used by DivRem. -/
def inputWord (w : Word (Expression (ZMod p))) : Vector (Clean.FExpr (ZMod p)) 4 :=
  #v[.expr w[0], .expr w[1], .expr w[2], .expr w[3]]

/-- The direct multiplication chip specializes the computed-operand witness. -/
def populateFE (b c : Word (Expression (ZMod p))) (is_mulh is_mulhsu is_mulw : Expression (ZMod p)) :
    Circuits.Types.MulOperation (Clean.FExpr (ZMod p)) :=
  populateFEW (inputWord b) (inputWord c) (.expr is_mulh) (.expr is_mulhsu) (.expr is_mulw)

/-- Whole-struct evaluation: the witness IR evaluates to `populate` (with the evaluated words and
flags abstracted). The `isU64` bounds keep the u64-sorted byte streams from wrapping; the flag
binarities plus the one-hot sum bound keep the sign selectors binary (SP1's `is_mulh`/`is_mulhsu`
are mutually exclusive opcode flags). -/
theorem populateFE_eval (env : ProverEnvironment (ZMod p))
    (b c : Word (Expression (ZMod p))) (is_mulh is_mulhsu is_mulw : Expression (ZMod p))
    (vb vc : Word (ZMod p)) (vh vhsu vw : ZMod p)
    (hvb : #v[Expression.eval env.toEnvironment b[0], Expression.eval env.toEnvironment b[1],
              Expression.eval env.toEnvironment b[2], Expression.eval env.toEnvironment b[3]] = vb)
    (hvc : #v[Expression.eval env.toEnvironment c[0], Expression.eval env.toEnvironment c[1],
              Expression.eval env.toEnvironment c[2], Expression.eval env.toEnvironment c[3]] = vc)
    (hh : Expression.eval env.toEnvironment is_mulh = vh)
    (hhsu : Expression.eval env.toEnvironment is_mulhsu = vhsu)
    (hw : Expression.eval env.toEnvironment is_mulw = vw)
    (hb : vb.isU64) (hc : vc.isU64)
    (hhb : vh = 0 ∨ vh = 1) (hhsub : vhsu = 0 ∨ vhsu = 1)
    (hsum : vh.val + vhsu.val ≤ 1) :
    Witgen.eval { env := env } (populateFE b c is_mulh is_mulhsu is_mulw)
      = populate vb vc vh vhsu vw := by
  exact populateFEW_eval env (inputWord b) (inputWord c)
    (.expr is_mulh) (.expr is_mulhsu) (.expr is_mulw) vb vc vh vhsu vw
    hvb hvc hh hhsu hw hb hc hhb hhsub hsum

/-- Elementwise corollary of `populateFE_eval`, in the exact shape the chip completeness seam's
per-cell witness obligations arrive in. -/
theorem populateFE_eval_cell (env : ProverEnvironment (ZMod p))
    (b c : Word (Expression (ZMod p))) (is_mulh is_mulhsu is_mulw : Expression (ZMod p))
    (vb vc : Word (ZMod p)) (vh vhsu vw : ZMod p)
    (hvb : #v[Expression.eval env.toEnvironment b[0], Expression.eval env.toEnvironment b[1],
              Expression.eval env.toEnvironment b[2], Expression.eval env.toEnvironment b[3]] = vb)
    (hvc : #v[Expression.eval env.toEnvironment c[0], Expression.eval env.toEnvironment c[1],
              Expression.eval env.toEnvironment c[2], Expression.eval env.toEnvironment c[3]] = vc)
    (hh : Expression.eval env.toEnvironment is_mulh = vh)
    (hhsu : Expression.eval env.toEnvironment is_mulhsu = vhsu)
    (hw : Expression.eval env.toEnvironment is_mulw = vw)
    (hb : vb.isU64) (hc : vc.isU64)
    (hhb : vh = 0 ∨ vh = 1) (hhsub : vhsu = 0 ∨ vhsu = 1)
    (hsum : vh.val + vhsu.val ≤ 1) (j : ℕ) (hj : j < 45) :
    Witgen.FExprOver.eval { env := env }
        ((toElements (populateFE b c is_mulh is_mulhsu is_mulw))[j]'(by
          have h45 : size Circuits.Types.MulOperation = 45 := rfl
          omega))
      = (toElements (populate vb vc vh vhsu vw))[j]'(by
          have h45 : size Circuits.Types.MulOperation = 45 := rfl
          omega) := by
  have h := congrArg
    (fun s : Circuits.Types.MulOperation (ZMod p) => (toElements s)[j]'(by
      have h45 : size Circuits.Types.MulOperation = 45 := rfl
      omega))
    (populateFE_eval env b c is_mulh is_mulhsu is_mulw vb vc vh vhsu vw
      hvb hvc hh hhsu hw hb hc hhb hhsub hsum)
  rw [show (Witgen.eval { env := env } (populateFE b c is_mulh is_mulhsu is_mulw) :
          Circuits.Types.MulOperation (ZMod p))
        = fromElements ((toElements (populateFE b c is_mulh is_mulhsu is_mulw)).map
            (Witgen.FExprOver.eval { env := env })) from rfl,
    ProvableType.toElements_fromElements] at h
  simpa [Vector.getElem_map] using h

omit [Fact (2 ^ 24 < p)] in
private lemma inputWord_congr (env env' : ProverEnvironment (ZMod p))
    (w : Word (Expression (ZMod p)))
    (same : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment w[i] = Expression.eval env'.toEnvironment w[i]) :
    ∀ (i : ℕ) (_ : i < 4),
      (inputWord w)[i].eval { env := env } = (inputWord w)[i].eval { env := env' } := by
  intro i hi
  interval_cases i <;> exact same _ (by decide)

omit [Fact (2 ^ 24 < p)] in
/-- Environment-locality of the whole witness payload (the `ComputableWitnesses` counterpart of
`populateFE_eval` — a congruence, so it needs no bounds). -/
@[computable_witnesses_law] theorem populateIR_congr (env env' : ProverEnvironment (ZMod p))
    (b c : Word (Expression (ZMod p))) (is_mulh is_mulhsu is_mulw : Expression (ZMod p))
    (hB : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment b[i] = Expression.eval env'.toEnvironment b[i])
    (hC : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment c[i] = Expression.eval env'.toEnvironment c[i])
    (hH : Expression.eval env.toEnvironment is_mulh
      = Expression.eval env'.toEnvironment is_mulh)
    (hHSU : Expression.eval env.toEnvironment is_mulhsu
      = Expression.eval env'.toEnvironment is_mulhsu)
    (hW : Expression.eval env.toEnvironment is_mulw
      = Expression.eval env'.toEnvironment is_mulw) :
    (Clean.WitgenIR.ofCompositeFExpr (populateFE b c is_mulh is_mulhsu is_mulw)).eval env
      = (Clean.WitgenIR.ofCompositeFExpr (populateFE b c is_mulh is_mulhsu is_mulw)).eval env' := by
  let payload := populateFE b c is_mulh is_mulhsu is_mulw
  have same : Witgen.eval { env := env } payload = Witgen.eval { env := env' } payload :=
    populateFEW_congr { env := env } { env := env' } (inputWord b) (inputWord c)
      (.expr is_mulh) (.expr is_mulhsu) (.expr is_mulw)
      (b' := inputWord b) (c' := inputWord c)
      (is_mulh' := .expr is_mulh) (is_mulhsu' := .expr is_mulhsu) (is_mulw' := .expr is_mulw)
      (inputWord_congr env env' b hB) (inputWord_congr env env' c hC) hH hHSU hW
  change (toElements payload).map (Witgen.FExprOver.eval { env := env }) =
    (toElements payload).map (Witgen.FExprOver.eval { env := env' })
  rw [Witgen.toElements_eval, Witgen.toElements_eval, same]

/-- The all-zero column struct — the witness on rows where the gadget is inactive and SP1 leaves
the struct unpopulated (`DivRemChip`'s `c_times_quotient_upper` on word rows; padding rows).
`productSpec_zero` (in `Formal`) proves the arithmetic facts; callers establish result placement. -/
def zeroCols : Circuits.Types.MulOperation (ZMod p) :=
  { carry := .replicate 16 0, product := .replicate 16 0,
    b_lower_byte := ⟨.replicate 4 0⟩, c_lower_byte := ⟨.replicate 4 0⟩,
    b_msb := 0, c_msb := 0, product_msb := ⟨0⟩,
    b_sign_extend := 0, c_sign_extend := 0 }

section ZeroFlatten

omit [Fact (2 ^ 24 < p)] in
/-- Every flattened cell of `zeroCols` is zero (the gated-composition else-branch fact, via the
navigator family above). -/
lemma zc_cell (i : ℕ) (hi : i < size Circuits.Types.MulOperation) :
    (toElements (zeroCols : Circuits.Types.MulOperation (ZMod p)))[i] = 0 := by
  refine toElements_rel (zeroCols (p := p)) (zeroCols (p := p)) (fun x _ => x = 0)
    ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl i hi <;> simp [zeroCols]

omit [Fact (2 ^ 24 < p)] in
/-- The flattened zero struct, as a `fromElements` of zeros (the shape `Witgen.eval_gateFE`'s
else branch produces). -/
lemma fromElements_zero :
    (fromElements (Vector.replicate (size Circuits.Types.MulOperation) 0)
      : Circuits.Types.MulOperation (ZMod p)) = zeroCols := by
  rw [ProvableType.ext_iff]
  intro i hi
  rw [ProvableType.toElements_fromElements, Vector.getElem_replicate]
  exact (zc_cell i hi).symm

end ZeroFlatten

end SP1Clean.MulOperation
