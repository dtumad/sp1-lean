//! Exact local comparison of the supervisor permutation row at the pinned release.
extern crate alloc;

use clean_backend::witness_generation::Direction;
use p3_air::{BaseEntry, BaseLeaf, SymbolicExpression as NativeExpr, SymbolicVariable};
use p3_field::PrimeField64;
use p3_koala_bear::KoalaBear as F;
use slop_air::{Air, BaseAir, PairCol, VirtualPairCol};
use slop_algebra::{AbstractField, Field, PrimeField64 as StockField};
use slop_uni_stark::{get_symbolic_constraints, Entry, SymbolicExpression as StockExpr};
use sp1_core_machine::syscall::precompiles::keccak256::KeccakPermuteChip;
use sp1_hypercube::{
    air::{InteractionScope, SP1_PROOF_NUM_PV_ELTS},
    InteractionBuilder, InteractionKind,
};
use sp1_primitives::SP1Field as S;
use std::collections::BTreeMap;

#[allow(dead_code, unused_imports, unused_variables, unused_parens)]
mod generated {
    include!(concat!(
        env!("CLEAN_ENSEMBLE_EXPORT_DIR"),
        "/keccak_permute.rs"
    ));
}

// Each monomial names the sorted physical column indices of its factors. Both
// evaluators use KoalaBear. Products of two canonical coefficients fit in u64.
const P: u64 = <S as StockField>::ORDER_U64;
#[derive(Clone, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
struct Polynomial(BTreeMap<Vec<usize>, u64>);

impl Polynomial {
    fn term(columns: Vec<usize>, c: u64) -> Self {
        let mut result = Self::default();
        result.accumulate(columns, c);
        result
    }
    fn accumulate(&mut self, columns: Vec<usize>, c: u64) {
        use std::collections::btree_map::Entry;
        match self.0.entry(columns) {
            Entry::Vacant(v) => {
                if c != 0 {
                    v.insert(c);
                }
            }
            Entry::Occupied(mut o) => {
                let sum = (*o.get() + c) % P;
                if sum == 0 {
                    o.remove();
                } else {
                    *o.get_mut() = sum;
                }
            }
        }
    }
    fn add(mut self, rhs: Self) -> Self {
        for (key, c) in rhs.0 {
            self.accumulate(key, c);
        }
        self
    }
    fn scale(mut self, n: u64) -> Self {
        for c in self.0.values_mut() {
            *c = (*c * n) % P;
        }
        self
    }
    fn mul(self, rhs: Self) -> Self {
        let mut result = Self::default();
        for (left, a) in self.0 {
            for (right, b) in &rhs.0 {
                let mut key = left.clone();
                key.extend(right);
                key.sort_unstable();
                result.accumulate(key, a * b % P);
            }
        }
        result
    }
    fn monic(self) -> Option<Self> {
        let first = *self.0.first_key_value()?.1;
        Some(self.scale(S::from_canonical_u64(first).inverse().as_canonical_u64()))
    }
}

fn native(expr: &NativeExpr<F>) -> Polynomial {
    use p3_air::SymbolicExpr::*;
    match expr {
        Leaf(BaseLeaf::Variable(v)) if v.entry == (BaseEntry::Main { offset: 0 }) => {
            Polynomial::term(vec![v.index], 1)
        }
        Leaf(BaseLeaf::Constant(c)) => Polynomial::term(vec![], c.as_canonical_u64()),
        Add { x, y, .. } => native(x).add(native(y)),
        Sub { x, y, .. } => native(x).add(native(y).scale(P - 1)),
        Mul { x, y, .. } => native(x).mul(native(y)),
        Neg { x, .. } => native(x).scale(P - 1),
        _ => panic!("unexpected native variable or row selector"),
    }
}

fn stock(expr: &StockExpr<S>) -> Polynomial {
    use slop_uni_stark::SymbolicExpression::*;
    match expr {
        Variable(v) if v.entry == (Entry::Main { offset: 0 }) => Polynomial::term(vec![v.index], 1),
        Constant(c) => Polynomial::term(vec![], c.as_canonical_u64()),
        Add { x, y, .. } => stock(x).add(stock(y)),
        Sub { x, y, .. } => stock(x).add(stock(y).scale(P - 1)),
        Mul { x, y, .. } => stock(x).mul(stock(y)),
        Neg { x, .. } => stock(x).scale(P - 1),
        _ => panic!("unexpected released variable or row selector"),
    }
}

fn affine(column: &VirtualPairCol<S>) -> Polynomial {
    let mut poly = Polynomial::term(vec![], column.constant.as_canonical_u64());
    for (variable, coeff) in &column.column_weights {
        let PairCol::Main(index) = variable else {
            panic!("unexpected fixed column")
        };
        poly.accumulate(vec![*index], coeff.as_canonical_u64());
    }
    poly
}

// With crate optimizations disabled, the 2,640-column generated Rust expression
// needs more stack than libtest's default on macOS.
#[test]
fn complete_permutation_row_matches_released_air() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(compare_permutation)
        .unwrap()
        .join()
        .unwrap();
}

fn equations(polynomials: impl Iterator<Item = Polynomial>) -> BTreeMap<Polynomial, usize> {
    let mut counts = BTreeMap::new();
    for polynomial in polynomials.filter_map(Polynomial::monic) {
        *counts.entry(polynomial).or_default() += 1;
    }
    counts
}

fn compare_permutation() {
    use generated::component_0 as row;
    assert_eq!(P, <F as PrimeField64>::ORDER_U64);
    let chip = KeccakPermuteChip::new();
    assert_eq!(row::WIDTH, <KeccakPermuteChip as BaseAir<S>>::width(&chip));
    let variables = (0..row::WIDTH)
        .map(|i| NativeExpr::<F>::from(SymbolicVariable::new(BaseEntry::Main { offset: 0 }, i)))
        .collect::<Vec<_>>();
    let lhs = equations(row::constraints(&variables).iter().map(native));
    let rhs = equations(
        get_symbolic_constraints::<S, _>(&chip, 0, SP1_PROOF_NUM_PV_ELTS)
            .iter()
            .map(stock),
    );
    assert_eq!(lhs.len(), rhs.len(), "distinct local equations");
    for (equation, count) in lhs {
        assert_eq!(rhs.get(&equation), Some(&count), "equation {equation:?}");
    }
    let mut builder = InteractionBuilder::new(0, row::WIDTH);
    chip.eval(&mut builder);
    let (sends, receives) = builder.interactions();
    let messages = row::interactions(&variables);
    assert_eq!((sends.len(), receives.len(), messages.len()), (1, 1, 2));
    for (message, released, direction) in [
        (&messages[0], &receives[0], Direction::Pull),
        (&messages[1], &sends[0], Direction::Push),
    ] {
        assert_eq!(message.channel, "SP1Keccak");
        assert_eq!(message.direction, direction);
        assert_eq!(released.scope, InteractionScope::Local);
        assert_eq!(released.kind, InteractionKind::Keccak);
        assert_eq!(
            native(&message.multiplicity),
            affine(&released.multiplicity)
        );
        assert_eq!(
            message.message.iter().map(native).collect::<Vec<_>>(),
            released.values.iter().map(affine).collect::<Vec<_>>()
        );
    }
}
