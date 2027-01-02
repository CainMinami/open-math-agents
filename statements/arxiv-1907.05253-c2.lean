-- corrects: arxiv-1907.05253
import Mathlib

/-!
# The singular stable-solution profile behind the dimension threshold 9

Source: https://arxiv.org/abs/1907.05253
Credit: @pankajarm; the problem and the surrounding theory are from Xavier Cabré's paper; the
example is the classical one (Joseph and Lundgren) recalled there as the reason for `n ≤ 9`.

Background result, not an answer to the question. We prove, in radial form, that
`u = -2 log r` solves `-Δu = 2(n-2) e^u` for `r > 0` in dimension `n ≥ 3`, that the linearized
potential `f'(u) = 2(n-2) e^u` equals `2(n-2)/r²`, and that `2(n-2) ≤ (n-2)²/4` (the sharp Hardy
constant) holds exactly when `n ≥ 10`. With Hardy's inequality (not proved here) this unbounded
solution is stable only for `n ≥ 10`. The `L^∞` bound for `5 ≤ n ≤ 9` is not covered.
-/

namespace OMA.S_arxiv_1907_05253_c2

/-- The radial Laplacian `u'' + (n-1)/r u'` of a radial profile `u` in dimension `n`. -/
noncomputable def radLap (n : ℕ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv u) r + ((n : ℝ) - 1) / r * deriv u r

/-- The singular profile `u(r) = -2 log r`. -/
noncomputable def sing (r : ℝ) : ℝ := -2 * Real.log r

theorem main : ∀ n : ℕ, 3 ≤ n →
    (∀ r : ℝ, 0 < r →
      -radLap n sing r = 2 * ((n : ℝ) - 2) * Real.exp (sing r) ∧
      2 * ((n : ℝ) - 2) * Real.exp (sing r) * r ^ 2 = 2 * ((n : ℝ) - 2)) ∧
    (2 * ((n : ℝ) - 2) ≤ ((n : ℝ) - 2) ^ 2 / 4 ↔ 10 ≤ n) := by
  sorry

end OMA.S_arxiv_1907_05253_c2
