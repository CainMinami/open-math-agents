-- corrects: arxiv-2606.01232
import Mathlib

/-!
# The small-exponent limit of residual-weighted sampling, https://arxiv.org/abs/2606.01232
Credit: @pankajarm

Background result for the setting of Evan Coleman's residual-weighted randomized Jacobi
(arXiv:2606.01232): component `j` is sampled with probability `p_ℓ(j) = |r_j|^ℓ / ∑_i |r_i|^ℓ`.
For a nonzero residual `r` and every `ℓ > 0` these probabilities sum to `1`, and as `ℓ → 0⁺` they
tend to the uniform distribution on the nonzero components (limit `1 / #{i | r_i ≠ 0}` there and
`0` elsewhere), as the source says. The instability of the iteration and the feedback-damping
mechanism asked about are not covered.
-/

namespace OMA.S_arxiv_2606_01232_c2

open Filter Topology

/-- Sampling probability of component `j` with exponent `ℓ`. -/
noncomputable def samp {n : ℕ} (ℓ : ℝ) (r : Fin n → ℝ) (j : Fin n) : ℝ :=
  |r j| ^ ℓ / ∑ i, |r i| ^ ℓ

theorem main : ∀ (n : ℕ) (r : Fin n → ℝ), r ≠ 0 →
    (∀ ℓ : ℝ, 0 < ℓ → ∑ j, samp ℓ r j = 1) ∧
    ∀ j, Tendsto (fun ℓ => samp ℓ r j) (𝓝[>] 0)
      (𝓝 (if r j = 0 then 0 else 1 / ((Finset.univ.filter fun i => r i ≠ 0).card : ℝ))) := by
  sorry

end OMA.S_arxiv_2606_01232_c2
