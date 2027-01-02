-- corrects: arxiv-2607.25760
import Mathlib

/-!
# Product Hermitian Jacobi polynomials as eigenfunctions of the Jacobi operator on the simplex

Source: https://arxiv.org/abs/2607.25760 (version 2), Section 3.5, Conjecture 3.13: "The product
Hermitian Jacobi polynomials on the simplex are eigenfunctions of the Hermitian Jacobi operator on
the simplex [...] when τ_j = (r_j, ..., r_j) for some r_j ∈ ℕ for 2 ≤ j ≤ k." For suitable indices
these eigenfunctions are zonal spherical functions of partial flag manifolds.

**What was wrong.** The statement was the textbook fact that eigenvectors of a symmetric operator
with different eigenvalues are orthogonal. Jacobi polynomials did not appear.

**What changed.** The conjecture is stated, for all k, all m ≥ 1, all indices and all partitions.

Notes.
* The operator is the one of Definition 3.5. The derivatives are the formal derivatives with
  respect to the matrix entries, as in the source. Here they are complex derivatives on tuples of
  complex matrices. The functions are polynomials, so an identity on the simplex of Hermitian
  matrices is the same as an identity for complex matrices.
* The product polynomials are given by formula (21) of the source. The Hermitian Jacobi polynomial
  is written with complete symmetric polynomials of the eigenvalues, as in Lemma 1.11. These
  depend only on the characteristic polynomial, so S⁻¹ Λ can replace S^(-1/2) Λ S^(-1/2), and no
  square root is needed. The normalisation of the Jacobi polynomials (value 1 at 0) plays no role.
* Correction of a misprint. Formula (21) prints the second index a_j without the term
  (k - j) m / 2. With the printed index the polynomials are not orthogonal for the measure (19),
  so Theorem 3.10 fails, and the conjecture fails for m = 1 as well, where the source says that
  it is known (the formula of Section 3.1 has the same gap). The change of variables of
  Proposition 3.9 gives the exponent with this term. With it, the eigenvalue for m = 1 is the one
  of Section 3.1.
* The indices j = 1, ..., k of the source are 0, ..., k - 1 here. The first partition is
  arbitrary. For a first partition alone (k = 1) and for m = 1 the result is known.
-/

namespace OMA.S_arxiv_2607_25760_c2

open Matrix Finset

/-- The coefficient of x^i in the Jacobi polynomial of degree n on [0, 1], for the weight
x^a (1 - x)^b, with value 1 at 0. -/
noncomputable def jacobiCoeff (n : ℕ) (a b : ℝ) (i : ℕ) : ℝ :=
  (-1) ^ i * (n.choose i : ℝ) *
    ∏ s ∈ range i, ((n + a + b + 1 + s) / (a + 1 + s))

/-- The complete symmetric polynomial of degree r in the eigenvalues of M: the coefficient of t^r
in 1 / det (1 - t M). -/
noncomputable def completeSymm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (r : ℕ) : ℂ :=
  PowerSeries.coeff r ((M.charpolyRev : PowerSeries ℂ)⁻¹)

/-- The Hermitian Jacobi polynomial of index (a, b) for the partition t (Lemma 1.11). -/
noncomputable def hermitianJacobi {m : ℕ} (a b : ℝ) (t : Fin m → ℕ)
    (M : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  Matrix.det (Matrix.of fun l c : Fin m =>
    ∑ i ∈ range (t l + (m - 1 - l.val) + 1),
      if m ≤ i + c.val + 1 then
        (jacobiCoeff (t l + (m - 1 - l.val)) (a - m / 2) (b - m / 2) i : ℂ) *
          completeSymm M (i + c.val + 1 - m)
      else 0)

/-- The second index a_j, with the term (k - j) m / 2. -/
noncomputable def secondIndex {k m : ℕ} [NeZero m] (κ : Fin (k + 1) → ℝ)
    (τ : Fin k → Fin m → ℕ) (j : Fin k) : ℝ :=
  2 * ∑ l ∈ univ.filter (fun l : Fin k => j < l), (τ l 0 : ℝ) +
    ∑ l ∈ univ.filter (fun l : Fin (k + 1) => j.castSucc < l), κ l +
    ((k : ℝ) - 1 - j.val) * m / 2

/-- The matrix 1 - Λ_1 - ... - Λ_{j-1}. -/
noncomputable def remainder {k m : ℕ} (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) (j : Fin k) :
    Matrix (Fin m) (Fin m) ℂ :=
  1 - ∑ u ∈ univ.filter (fun u : Fin k => u < j), Λ u

/-- The product Hermitian Jacobi polynomial on the simplex. -/
noncomputable def productJacobi {k m : ℕ} [NeZero m] (κ : Fin (k + 1) → ℝ)
    (τ : Fin k → Fin m → ℕ) (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∏ j : Fin k, (remainder Λ j).det ^ (τ j 0) *
    hermitianJacobi (κ j.castSucc) (secondIndex κ τ j) (τ j) ((remainder Λ j)⁻¹ * Λ j)

/-- The derivative with respect to the entry (a, b) of the matrix Λ_j. -/
noncomputable def partialDeriv {k m : ℕ} (j : Fin k) (a b : Fin m)
    (f : (Fin k → Matrix (Fin m) (Fin m) ℂ) → ℂ) (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  deriv (fun z : ℂ => f (Function.update Λ j (Λ j + Matrix.single a b z))) 0

/-- The Hermitian Jacobi operator on the simplex (Definition 3.5). -/
noncomputable def jacobiOperator {k m : ℕ} (κ : Fin (k + 1) → ℝ)
    (f : (Fin k → Matrix (Fin m) (Fin m) ℂ) → ℂ) (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  (∑ j : Fin k, ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (1 - Λ j) a d * Λ j c b * partialDeriv j a b (partialDeriv j c d f) Λ) -
    (1 / 2) * (∑ j : Fin k, ∑ l : Fin k, if j = l then 0 else
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        (Λ j a d * Λ l c b + Λ j c b * Λ l a d) * partialDeriv j a b (partialDeriv l c d f) Λ) +
    ∑ j : Fin k, ∑ a : Fin m, ∑ b : Fin m,
      ((if a = b then ((κ j.castSucc + m / 2 : ℝ) : ℂ) else 0) -
        (((∑ i, κ i) + (k + 1) * m / 2 : ℝ) : ℂ) * Λ j a b) * partialDeriv j a b f Λ

/-- If all partitions after the first one are rectangular with m rows, the product Hermitian Jacobi
polynomial is an eigenfunction. -/
theorem main : ∀ (k m : ℕ) [NeZero m] (κ : Fin (k + 1) → ℝ) (τ : Fin k → Fin m → ℕ),
    (∀ i, (m : ℝ) / 2 - 1 < κ i) → (∀ j, Antitone (τ j)) →
    (∀ j : Fin k, 0 < j.val → ∀ i, τ j i = τ j 0) →
    ∃ c : ℂ, ∀ Λ : Fin k → Matrix (Fin m) (Fin m) ℂ,
      (∀ j, (remainder Λ j).det ≠ 0) →
      jacobiOperator κ (productJacobi κ τ) Λ = c * productJacobi κ τ Λ := by
  sorry

end OMA.S_arxiv_2607_25760_c2
