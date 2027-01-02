-- corrects: arxiv-1804.01480
import Mathlib

/-!
# Affine Gaudin models and hypergeometric functions on affine opers: the quadratic affine Gaudin Hamiltonians commute

Source: https://arxiv.org/abs/1804.01480 (Sylvain Lacroix, Benoit Vicedo, Charles A. S. Young, 2018-04-04)
Credit: @pankajarm

## The question
From the abstract: We conjecture that quantum Gaudin models in affine types admit families of local
higher Hamiltonians, labelled by the (countably infinite set of) exponents, whose eigenvalues are given by
functions on a space of meromorphic opers associated with the Langlands dual Lie algebra.
A second conjecture gives the form of these Hamiltonians as hypergeometric integrals. In the detailed
form of the conjecture (section Conjectures on affine Gaudin Hamiltonians) the higher Hamiltonians are to
commute with the quadratic Hamiltonians H_i and with the diagonal action of the affine algebra.

## What is stated
This is BACKGROUND: the theorem concerns only the quadratic Hamiltonians H_1, ..., H_N, on which the
conjecture is built; the paper recalls their commutativity as known.
Let g be a complex Lie algebra with a symmetric invariant bilinear form κ, a finite basis I^a and a dual basis I_a
with κ(I^a, I_b) = δ_ab. Let V carry N mutually commuting smooth actions of the untwisted affine Kac-Moody algebra of g,
that is of the central extension of g[t, t⁻¹] together with the derivation d = t ∂_t, where the central element k acts
in the i-th copy as a number. Smooth means that every vector is killed by x tⁿ for all large n. Let
z_1, ..., z_N be distinct complex numbers. With x_n for x tⁿ put, as in the paper,
  H_i = ∑_{j ≠ i} ( k^(i) d^(j) + d^(i) k^(j) + ∑_{n ∈ ℤ} ∑_a I_{a,-n}^(i) I^{a (j)}_n ) / (z_i - z_j).
Then
1. applied to any vector, the sum over n has only finitely many nonzero terms;
2. the H_i are linear operators on V, and H_i commutes with H_j for all i and j;
3. every H_i commutes with the diagonal action ∑_k x_n^(k) of every x tⁿ, and with ∑_k d^(k).

Conventions. The paper works in a completion of the N-fold tensor power of the enveloping algebra, or on tensor products of
highest weight modules; here the operators act on a space V with N commuting smooth actions, and it is not
proved in Lean that tensor products are of this kind. The Lie algebra g need not be simple. In the Lean text I is the basis I^a and
I' is the dual basis I_a.

Not covered: the existence of any higher Hamiltonian (exponent greater than 1), their form as integrals, all
statements on eigenvalues and opers, twisted affine types, and the completed enveloping algebra itself. Both conjectures stay untouched.

## How it is settled
Let Ω_ij be the numerator in H_i. Invariance of ∑_a I_a ⊗ I^a, a shift of the summation index by m, and
the cancellation of the central terms against the terms with d show that Ω_ij commutes with x_m^(i) + x_m^(j)
and with d^(i) + d^(j). Hence Ω_ij commutes with Ω_ik + Ω_jk, and with Ω_kl when i, j, k, l are
distinct. Commutativity of the H_i follows from these relations and the partial fraction identity for
1/(z_i - z_j), 1/(z_i - z_k), 1/(z_j - z_k). This is the classical argument; only the Lean proof is new.

## Earlier work
The parent stated the product rule for logarithmic derivatives in a ring with a derivation (Lemma 3.4 of the paper), which
involves no Gaudin model; this was pointed out in issue 265570 by CydeWeys.
The result itself is well known; the paper refers to work of Schechtman and Varchenko and of Reshetikhin and Varchenko
for the quadratic Hamiltonians of symmetrizable Kac-Moody algebras.
-/


namespace OMA.S_arxiv_1804_01480_c2

/-- `N` mutually commuting smooth actions, on one complex vector space `V`, of the untwisted affine
Kac-Moody algebra of `g`, the extension of `g[t, t⁻¹]` by a central element `k` and the derivation
`d = t ∂_t`, with `k` acting as the number `level i` in the `i`-th action. `J i n x` is the action of
`x tⁿ` and `D i` is the action of `d`, both in the `i`-th copy. -/
structure AffineSites {g : Type} [LieRing g] [LieAlgebra ℂ g] (κ : LinearMap.BilinForm ℂ g) (N : ℕ)
    (V : Type) [AddCommGroup V] [Module ℂ V] where
  /-- the action of `x tⁿ` in the `i`-th copy -/
  J : Fin N → ℤ → g →ₗ[ℂ] Module.End ℂ V
  /-- the action of the derivation `t ∂_t` in the `i`-th copy -/
  D : Fin N → Module.End ℂ V
  /-- the number by which the central element of the `i`-th copy acts -/
  level : Fin N → ℂ
  /-- the affine relation `[x tᵐ, y tⁿ] = [x, y] tᵐ⁺ⁿ + m δ_{m+n,0} κ(x, y) k` -/
  rel : ∀ i m n x y, J i m x * J i n y - J i n y * J i m x =
    J i (m + n) ⁅x, y⁆ + (if m + n = 0 then (m : ℂ) * κ x y * level i else 0) • 1
  /-- the relation `[d, x tⁿ] = n x tⁿ` -/
  relD : ∀ i n x, D i * J i n x - J i n x * D i = (n : ℂ) • J i n x
  /-- different copies commute -/
  comm : ∀ i j, i ≠ j → ∀ m n x y, Commute (J i m x) (J j n y)
  /-- different copies commute -/
  commD : ∀ i j, i ≠ j → ∀ n x, Commute (D i) (J j n x)
  /-- different copies commute -/
  commDD : ∀ i j, i ≠ j → Commute (D i) (D j)
  /-- every vector is killed by `x tⁿ` for all large `n` -/
  smooth : ∀ i x v, ∃ M : ℤ, ∀ n, M ≤ n → J i n x v = 0

/-- The numerator of the quadratic Hamiltonian for the sites `i` and `j`, applied to `v`:
`k⁽ⁱ⁾ d⁽ʲ⁾ + d⁽ⁱ⁾ k⁽ʲ⁾ + ∑_{n ∈ ℤ} ∑_a I_{a,-n}⁽ⁱ⁾ I^{a(j)}_n`. Here `I` is a basis of `g` and `I'` is the dual
basis. The sum over `n` is a sum over its finite support. -/
noncomputable def pairTerm {g : Type} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
    {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (A : AffineSites κ N V)
    {ι : Type} [Fintype ι] (I I' : Module.Basis ι ℂ g) (i j : Fin N) (v : V) : V :=
  A.level i • A.D j v + A.level j • A.D i v +
    ∑ᶠ n : ℤ, ∑ a, A.J i (-n) (I' a) (A.J j n (I a) v)

/-- The quadratic Gaudin Hamiltonian `H_i = ∑_{j ≠ i} (numerator for i, j) / (z_i - z_j)`, applied to
`v`. -/
noncomputable def hamiltonian {g : Type} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
    {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (A : AffineSites κ N V)
    {ι : Type} [Fintype ι] (I I' : Module.Basis ι ℂ g) (z : Fin N → ℂ) (i : Fin N) (v : V) : V :=
  ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ • pairTerm A I I' i j v

theorem main : ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] (κ : LinearMap.BilinForm ℂ g),
    (∀ x y, κ x y = κ y x) → (∀ x y w, κ ⁅x, y⁆ w = κ x ⁅y, w⁆) →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (I I' : Module.Basis ι ℂ g),
    (∀ a b, κ (I a) (I' b) = if a = b then 1 else 0) →
    ∀ (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (A : AffineSites κ N V)
      (z : Fin N → ℂ), Function.Injective z →
    (∀ i j, i ≠ j → ∀ v,
      {n : ℤ | ∑ a, A.J i (-n) (I' a) (A.J j n (I a) v) ≠ 0}.Finite) ∧
    ∃ H : Fin N → Module.End ℂ V,
      (∀ i v, H i v = hamiltonian A I I' z i v) ∧
      (∀ i j, Commute (H i) (H j)) ∧
      (∀ i n x, Commute (H i) (∑ k, A.J k n x)) ∧
      (∀ i, Commute (H i) (∑ k, A.D k)) := by
  sorry

end OMA.S_arxiv_1804_01480_c2
