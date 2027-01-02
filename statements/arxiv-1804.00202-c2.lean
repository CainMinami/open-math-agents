-- corrects: arxiv-1804.00202
import Mathlib

/-!
# Integrability of the power-law memory kernel: the diffusive and subdiffusive regimes

Source: Nathan Glatt-Holtz, David Herzog, Scott McKinley and Hung Nguyen, "The Generalized
Langevin Equation with a power-law memory in a nonlinear potential well",
https://arxiv.org/abs/1804.00202, the constants (2.4) and the kernel (2.5).
Credit: @pankajarm

This is a background result; uniqueness of the invariant probability measure when K is not
integrable (the site question) is not covered. With c_k = k^(-(1+αβ)) and λ_k = k^(-β) for
k ≥ 1 (index n stands for k = n + 1), the kernel K(t) = ∑ c_k e^(-λ_k t) has K(0) = ∑ c_k finite,
and its integral over (0, ∞), which termwise is ∑ c_k / λ_k, is finite exactly when α > 1. So
the non-integrable case of the question is exactly 0 < α ≤ 1. The integral itself is not
formalized; `main` is stated for the series ∑ c_k / λ_k.
-/

namespace OMA.S_arxiv_1804_00202_c2

/-- c_k = k^(-(1+αβ)) with k = n + 1. -/
noncomputable def c (α β : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(1 + α * β))

/-- λ_k = k^(-β) with k = n + 1. -/
noncomputable def lam (β : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-β)

theorem main : ∀ α β : ℝ, 0 < α → 0 < β →
    Summable (c α β) ∧ (Summable (fun n => c α β n / lam β n) ↔ 1 < α) := by
  sorry

end OMA.S_arxiv_1804_00202_c2
