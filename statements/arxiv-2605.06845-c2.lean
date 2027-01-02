-- corrects: arxiv-2605.06845
import Mathlib

/-!
# The Gaussian kernel is super-smooth of order 2 and satisfies Assumption 2

Source: https://arxiv.org/abs/2605.06845 (Nicola Bariletto, Dung Le, Alessandro Rinaldo and Nhat Ho,
*Convergence Rates for Latent Mixing Measures in Infinite Homoscedastic Location-Scale Mixture
Models*), the first two claims of the Gaussian-kernel theorem of Section 4.1 (Examples).
Credit: @pankajarm

This is a background result. For the Gaussian kernel `f(· | 0, Σ)`, the law `N(0, Σ)` (Mathlib's
`multivariateGaussian 0 Σ`), and `Σ` in `S⁺_d(λ_min, λ_max)` (positive semidefinite, quadratic form
between `λ_min ‖ξ‖²` and `λ_max ‖ξ‖²`), `main` proves: the characteristic function `Φ_Σ` is
super-smooth of order 2, `exp(-(λ_max/2)‖ξ‖²) ≤ |Φ_Σ(ξ)| ≤ exp(-(λ_min/2)‖ξ‖²)`; and the paper's
Assumption 2 holds with `Ξ(t) = t`, `p = 2` and constant `1/2`:
`|Φ_Σ'(ξ) - Φ_Σ(ξ)| ≤ (1/2) ‖Σ - Σ'‖_op ‖ξ‖² max(|Φ_Σ'(ξ)|, |Φ_Σ(ξ)|)`, with the `ℓ²` operator norm.
Not covered: Assumption 1 (the function `Ψ`), the inverse bounds between mixture densities and
mixing measures, and the posterior contraction rates the site asks for.

Earlier edition. The edition arxiv-2605.06845 (flag of 2026-12-13, citing PR 206863) states the
auxiliary inequality of Lemma 11 of Appendix B (inverting `x ≤ M y log y`), a different step.
Earlier work. Both claims are the paper's (the Gaussian-kernel theorem of Section 4.1); the formula
for the characteristic function is Mathlib's `charFun_multivariateGaussian`. No earlier Lean proof
found (no GitHub search run, per this pool's rule).
-/

namespace OMA.S_arxiv_2605_06845_c2

open MeasureTheory ProbabilityTheory Matrix

/-- `S⁺_d(λ_min, λ_max)`: positive semidefinite `d × d` matrices whose quadratic form lies between
`λ_min ‖ξ‖²` and `λ_max ‖ξ‖²`, i.e. whose eigenvalues lie in `[λ_min, λ_max]`. -/
def scaleSet (d : ℕ) (lmin lmax : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {S | S.PosSemidef ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
    lmin * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ S *ᵥ ξ ∧ ξ ⬝ᵥ S *ᵥ ξ ≤ lmax * ‖ξ‖ ^ 2}

/-- The characteristic function `Φ_Σ(ξ)` of the Gaussian kernel `f(· | 0, Σ)`, i.e. of `N(0, Σ)`. -/
noncomputable def Φ (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  charFun (multivariateGaussian 0 S) ξ

/-- The operator norm of a matrix acting on `ℝ^d` with the Euclidean norm. -/
noncomputable def opNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖

theorem main : ∀ (d : ℕ) (lmin lmax : ℝ), 0 < lmin → lmin ≤ lmax →
    (∀ S ∈ scaleSet d lmin lmax, ∀ ξ : EuclideanSpace ℝ (Fin d),
      Real.exp (-(lmax / 2) * ‖ξ‖ ^ 2) ≤ ‖Φ d S ξ‖ ∧
      ‖Φ d S ξ‖ ≤ Real.exp (-(lmin / 2) * ‖ξ‖ ^ 2)) ∧
    (∀ S ∈ scaleSet d lmin lmax, ∀ S' ∈ scaleSet d lmin lmax, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖Φ d S' ξ - Φ d S ξ‖ ≤ (1 / 2) * opNorm (S - S') * ‖ξ‖ ^ 2 * max ‖Φ d S' ξ‖ ‖Φ d S ξ‖) := by
  sorry

end OMA.S_arxiv_2605_06845_c2
