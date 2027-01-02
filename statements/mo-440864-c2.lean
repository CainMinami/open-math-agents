-- corrects: mo-440864
import Mathlib

/-!
# A whole-space maximum principle with an exponential growth bound

Source: https://mathoverflow.net/questions/440864
Credit: @dzako, @yhay81

The question asks to prove a whole-space maximum principle: for `0 < a₁ < 1`,
`0 ≤ δ ≤ √(1 - a₁) / 2`, `C > 0`, and `u ∈ C²(ℝ^N)` satisfying
`u(x) ≤ C exp(δ ∑ |x_i|)` and `-Δu + u ≤ 0` on `ℝ^N`, must `u ≤ 0` on `ℝ^N`?
(In the post's attempt, `a₁ H(x) > 0` requires `a₁ > 0`.)

The parent statement `mo-440864` omitted `0 < a₁`, allowing `a₁ = -3` and `δ = 1`, where
`u(x) = exp(x_0)` on `ℝ¹` trivially refutes the claim.

`main` states the corrected claim with `0 < a₁` and `a₁ < 1`. Not covered: the
dimension-dependent condition `N δ² < 1` under which the maximum principle does hold.
-/

namespace OMA.S_mo_440864_c2

noncomputable def laplacian {N : ℕ} (u : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i, deriv (deriv (fun t : ℝ => u (x + Pi.single i t))) 0

theorem main :
    ∀ (N : ℕ), 0 < N → ∀ a₁ δ C : ℝ,
      0 < a₁ → a₁ < 1 → 0 ≤ δ → δ ≤ Real.sqrt (1 - a₁) / 2 → 0 < C →
      ∀ u : (Fin N → ℝ) → ℝ, ContDiff ℝ 2 u →
        (∀ x, u x ≤ C * Real.exp (δ * ∑ i, |x i|)) →
        (∀ x, -laplacian u x + u x ≤ 0) →
        ∀ x, u x ≤ 0 := by
  sorry

end OMA.S_mo_440864_c2
