-- corrects: arxiv-2203.10025
import Mathlib

/-!
Sharp estimates for the hypergeometric functions related to root systems of type A and of rank 1,
https://arxiv.org/abs/2203.10025 (Piotr Graczyk, Patrice Sawyer)

Conjecture 1.1 of the paper: for X, λ in the closed positive chamber and every root system,
φ_λ(e^X) ≍ e^{(λ-ρ)(X)} ∏ (1 + α(X)) / (1 + α(λ) α(X))^k · ((1 + α(λ)(1 + α(X))) / (1 + α(λ)))^(k-1),
with constants that do not depend on X or λ.

Partial answer: `main` proves this two-sided estimate, with the explicit constants 1/2 and 4, for the root system A_1
with multiplicity k = 1 (the complex case of rank one), for all λ ≥ 0 and all t ≥ 0. It also gives the closed form of
the function. Higher rank and other multiplicities are not covered. This case is known: it is contained in
Theorem 1.3 of the paper, and for k = 1 in earlier work of the authors.

Model: the chamber is [0, ∞), X = t, the root is α(X) = 2t, α(λ) = 2λ, ρ = 1. The function φ_λ is characterised, as usual,
as the C² solution with φ(0) = 1 of the radial equation φ'' + 2 coth(t) φ' = (λ² - 1) φ for t > 0. For k = 1 the last
factor of the conjecture equals 1, so the right-hand side is `bound` below.

The parent stated only an auxiliary real inequality (Lemma 4.1), without any hypergeometric function.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2203_10025_c2

/-- `φ` is the hypergeometric function of type `A_1`, multiplicity `1`, spectral parameter `l`. -/
def IsHypergeometric (l : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ φ 0 = 1 ∧
    ∀ t > 0, deriv (deriv φ) t + 2 * (Real.cosh t / Real.sinh t) * deriv φ t = (l ^ 2 - 1) * φ t

/-- The right-hand side of Conjecture 1.1 with `α(X) = 2t`, `α(λ) = 2l`, `ρ = 1`, `k = 1`. -/
noncomputable def bound (l t : ℝ) : ℝ :=
  Real.exp ((l - 1) * t) * ((1 + 2 * t) / (1 + (2 * l) * (2 * t)))

theorem main : ∀ (l : ℝ) (φ : ℝ → ℝ), 0 ≤ l → IsHypergeometric l φ →
    (∀ t ≥ 0, (0 < l → φ t * Real.sinh t = Real.sinh (l * t) / l) ∧ (l = 0 → φ t * Real.sinh t = t)) ∧
    ∀ t ≥ 0, 1 / 2 * bound l t ≤ φ t ∧ φ t ≤ 4 * bound l t := by sorry

end OMA.S_arxiv_2203_10025_c2
