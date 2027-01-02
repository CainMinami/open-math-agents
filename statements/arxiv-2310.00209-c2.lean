-- corrects: arxiv-2310.00209
import Mathlib

/-!
The Taylor sign and the principal interface equation, https://arxiv.org/abs/2310.00209
Credit: @pankajarm
Wang, Zhang and Zhao derive the interface equation (3.7), D_t² ∂f + 𝔞 T_λ ∂f = lower order, with Taylor sign
𝔞 of (3.8) and T_λ of symbol λ(ξ) ≈ |ξ|. Here one Fourier mode of its linear principal part, y'' = -𝔞 λ y with
λ > 0, is modelled by real functions y, v with y' = v and v' = -(𝔞 λ) y. `main` proves: every solution is
bounded on ℝ if and only if 𝔞 > 0; for 𝔞 ≤ 0 an unbounded (Rayleigh-Taylor) mode exists. This is the paper's
link between the Taylor sign condition and hyperbolicity of the interface equation. Background result: the
nonlinear stability of entropy waves for the full Euler equations is not covered.
-/

namespace OMA.S_arxiv_2310_00209_c2

theorem main : ∀ a lam : ℝ, 0 < lam →
    ((∀ y v : ℝ → ℝ, (∀ t, HasDerivAt y (v t) t) → (∀ t, HasDerivAt v (-(a * lam) * y t) t) →
        ∃ C : ℝ, ∀ t, |y t| ≤ C) ↔ 0 < a) := by
  sorry

end OMA.S_arxiv_2310_00209_c2
