-- corrects: arxiv-1811.06102
import Mathlib

/-!
# CHL Calabi-Yau threefolds: counting isogenies with a marked torsion point (the diagonal curves)

Source: https://arxiv.org/abs/1811.06102 (Jim Bryan, Georg Oberdieck, 2018-11-14)
Credit: @pankajarm

## The question
From the abstract: We conjecture that the primitive Donaldson-Thomas partition function of elliptic CHL models
is a Siegel modular form, namely the Borcherds lift of the corresponding twisted-twined elliptic genera which
appear in Mathieu moonshine. A second conjecture gives a formula for all order two CHL models.
To our knowledge both are open in general; the paper proves several base cases.

## What is stated
This is BACKGROUND: the lattice count behind one step of a base case. In the proof of the paper's theorem on the t^0
coefficient of the partition function, the contribution of the diagonal curves in S × E is
found by counting degree d homomorphisms f from a fibre F of S to E which send a marked N-torsion point s of F to the
fixed N-torsion point e_1 of E.
The theorem counts such pairs (f, s) for a fixed lattice. Let E = ℂ/(ℤ × ℤ) and let e_1 be the class of
(0, 1)/N. Then for all N, d ≥ 1 the set of pairs (M, C), where M is a subgroup of index d of ℤ × ℤ (this is f from
F = ℂ/M to E) and C is a class of M modulo N M whose elements are congruent to (0, 1) modulo N (this is the
N-torsion point s of F with f(s) = e_1), is finite and has exactly
  ∑_{m | gcd(N, d)} μ(m) σ(d/m)
elements, where σ is the sum of divisors. This is the coefficient sum which appears in the paper's lemma on the number of diagonal curves,
up to its constant factor 48/φ_2(N), φ_2(N) being the number of points of order N on E.

Conventions. The theorem is about lattices only; the translation into elliptic curves in the docstrings is the usual one. The
basis of the lattice of E is chosen so that e_1 is (0, 1)/N.

Not covered: K3 surfaces, elliptic fibrations and the constant factor 48/φ_2(N) in the paper's lemma, Hilbert schemes and
Donaldson-Thomas invariants, the other coefficients, Borcherds lifts and Siegel modular forms. Neither conjecture is touched.

## How it is settled
Every subgroup of finite index has a unique basis (a, 0), (b, c) with a, c > 0 and 0 ≤ b < a, and its index is a c. A
marked point exists only if c is prime to N, and for each divisor c of d prime to N there are exactly d/c pairs.
Möbius inversion turns ∑ d/c over these c into the stated sum. The paper counts instead by factoring f through a
quotient of F and credits Greg Martin for help with its proof; the count with normal forms is a different, elementary route.

## Earlier work
The parent stated Lemma 1.3 of the paper, on coinvariants of a lattice modulo torsion and the averaging map, which the paper proves and which
is not one of the conjectures; this was pointed out in issue 267172 by CydeWeys.
The count here is classical in nature (it is a coefficient of an Eisenstein series of level N); the Lean proof is new.
-/


namespace OMA.S_arxiv_1811_06102_c2

open ArithmeticFunction.Moebius ArithmeticFunction.sigma

/-- Pairs `(M, C)`. Here `M` is a subgroup of index `d` of the lattice `ℤ × ℤ`, that is a degree `d`
homomorphism `F = ℂ/M → E = ℂ/(ℤ × ℤ)` up to isomorphism of the source, and `C` is a class of `M` modulo `N M` whose
elements are congruent to `(0, 1)` modulo `N`, that is an `N`-torsion point `s` of `F` (the class of
`v / N` for `v` in `C`) which is mapped to the fixed point `(0, 1) / N` of `E`. -/
def markedIsogenies (N d : ℕ) : Set (AddSubgroup (ℤ × ℤ) × Set (ℤ × ℤ)) :=
  {P | P.1.index = d ∧ ∃ v ∈ P.1, (N : ℤ) ∣ v.1 ∧ (N : ℤ) ∣ v.2 - 1 ∧
    P.2 = {u | ∃ m ∈ P.1, u = v + (N : ℤ) • m}}

theorem main : ∀ N d : ℕ, 0 < N → 0 < d →
    (markedIsogenies N d).Finite ∧
    ((markedIsogenies N d).ncard : ℤ) = ∑ m ∈ (Nat.gcd N d).divisors, μ m * (σ 1 (d / m) : ℤ) := by
  sorry

end OMA.S_arxiv_1811_06102_c2
