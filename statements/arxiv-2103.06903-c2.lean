-- corrects: arxiv-2103.06903
import Mathlib

/-!
Pre-canonical bases on affine Hecke algebras, https://arxiv.org/abs/2103.06903
(Nicolas Libedinsky, Leonardo Patimo, David Plaza)

Question (Conjecture 1.6 of the paper): "If Φ is a root system of type A_n, for each i we have
N^{i+1}_λ ∈ ∑_{μ ∈ X⁺} ℕ[q] N^i_μ", that is, the expansion of each pre-canonical basis in the
previous one is positive.

Background result (these cases are already proved in the paper): `main` proves the positivity for the
last two steps in every rank: from N^{n+1}, the
canonical (Kazhdan-Lusztig) basis, to N^n for all n ≥ 2, and from N^n to N^{n-1} for all n ≥ 4.
These cases are contained in Theorem 1.4 of the paper (which covers i ≥ n/2 + 1 and gives explicit
formulas). Not covered: the lower steps, in particular the open range 2 ≤ i < n/2 + 1 for n ≥ 5.

Model: the spherical Hecke algebra of type A_n is used through the Satake isomorphism and the Weyl
character formula. A weight is a vector in ℤ^{n+1}, dominant when its entries are weakly decreasing
(the shift by multiples of (1, ..., 1) plays no role), and the canonical basis element of λ is the
alternating sum `H λ` = ∑_σ sign(σ) e^{σ(λ + ρ)}, the numerator of the Weyl character. For every
weight λ this is the extended element H̃_λ of the paper: it changes sign under the dot action of
the simple reflections and vanishes at singular weights. Then `N i λ` is Definition 2.9,
∑_{I ⊆ Φ^{≥i}} (-q)^{|I|} H̃_{λ - ∑ I}, for i ≥ 2. The isomorphism itself is not formalized.

The parent statement was an abstract form of the reflection identity of Proposition 4.3, which
does not mention the positivity.

Credit: @pankajarm
-/

namespace OMA.S_arxiv_2103_06903_c2

open Polynomial

/-- Formal `ℤ[q]`-linear combinations of exponentials `e^μ`, `μ ∈ ℤ^{n+1}`; `q` is `X`. -/
abbrev Alg (n : ℕ) := (Fin (n + 1) → ℤ) →₀ ℤ[X]

/-- A representative of the half-sum of the positive roots: `(0, -1, ..., -n)`. -/
def rho (n : ℕ) : Fin (n + 1) → ℤ := fun i => -(i : ℤ)

/-- The extended canonical basis `H̃_λ`, as the alternant with exponent `λ + ρ`. -/
noncomputable def H {n : ℕ} (l : Fin (n + 1) → ℤ) : Alg n :=
  ∑ s : Equiv.Perm (Fin (n + 1)),
    Finsupp.single (fun i => (l + rho n) (s i)) (((Equiv.Perm.sign s : ℤˣ) : ℤ) : ℤ[X])

/-- The root `ε_a - ε_b` attached to the pair `(a, b)`. -/
def root {n : ℕ} (r : Fin (n + 1) × Fin (n + 1)) : Fin (n + 1) → ℤ :=
  Pi.single r.1 1 - Pi.single r.2 1

/-- The positive roots `ε_a - ε_b`, `a < b`, of height `b - a` at least `i`. -/
def rootsGE (n i : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  {r | r.1 < r.2 ∧ (r.1 : ℕ) + i ≤ r.2}

/-- The pre-canonical basis element `N^i_λ`. -/
noncomputable def N {n : ℕ} (i : ℕ) (l : Fin (n + 1) → ℤ) : Alg n :=
  ∑ I ∈ (rootsGE n i).powerset, (-X : ℤ[X]) ^ I.card • H (l - ∑ r ∈ I, root r)

/-- The combinations of the `N^i_μ`, `μ` dominant, with coefficients in `ℕ[q]`. -/
noncomputable def positiveCone (n i : ℕ) : AddSubmonoid (Alg n) :=
  AddSubmonoid.closure {y | ∃ (k : ℕ) (m : Fin (n + 1) → ℤ), Antitone m ∧ y = (X : ℤ[X]) ^ k • N i m}

theorem main : ∀ n i : ℕ, (2 ≤ n ∧ i = n) ∨ (4 ≤ n ∧ i = n - 1) →
    ∀ l : Fin (n + 1) → ℤ, Antitone l → N (i + 1) l ∈ positiveCone n i := by sorry

end OMA.S_arxiv_2103_06903_c2
