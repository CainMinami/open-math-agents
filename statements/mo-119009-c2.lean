-- corrects: mo-119009
import Mathlib

/-!
Radius of convergence to be proved more precisely (differential equation), https://mathoverflow.net/questions/119009
Credit: @pankajarm

For `k ≠ 0` and the coefficients `R 2, R 4, R 6, …` given by the recurrence of the question, we prove that the series
`r(t) = ∑_{n ≥ 1} R_{2n} t^{2n}` converges for real `|t| < 3/2`, that its sum solves `r'^2 + r^2 = (k t)^2` there with
`r(0) = 0`, and that the series diverges for every real `|t| > 16`. So its radius of convergence is finite and lies
between `3/2` and `16`, for every `k ≠ 0`.
Partial answer: the question asks for a proof that the radius is near `7/2`. These two bounds are consistent with that
value but much weaker, and the exact radius is left open here.
-/

namespace OMA.S_mo_119009_c2

/-- The recurrence of the question for the even-indexed coefficients `R 2, R 4, R 6, …`. -/
def IsCoeffs (k : ℝ) (R : ℕ → ℝ) : Prop :=
  R 2 = k / 2 ∧ R 4 = -k / 32 ∧
    ∀ n : ℕ, 3 ≤ n → R (2 * n) = -R (2 * n - 2) / (8 * n) - 1 / (4 * k * n) *
      ∑ i ∈ Finset.Icc 1 (n - 2),
        (R (2 * i) + 4 * (i + 1) * (n - i) * R (2 * i + 2)) * R (2 * n - 2 * i)

/-- The sum `r(t) = ∑_{n ≥ 1} R_{2n} t^{2n}`. -/
noncomputable def r (R : ℕ → ℝ) (t : ℝ) : ℝ := ∑' n : ℕ, R (2 * (n + 1)) * t ^ (2 * (n + 1))

theorem main : ∀ (k : ℝ) (R : ℕ → ℝ), k ≠ 0 → IsCoeffs k R →
    (∀ t : ℝ, |t| < 3 / 2 →
      Summable (fun n : ℕ => R (2 * (n + 1)) * t ^ (2 * (n + 1))) ∧
      DifferentiableAt ℝ (r R) t ∧ deriv (r R) t ^ 2 + r R t ^ 2 = (k * t) ^ 2) ∧
    r R 0 = 0 ∧
    (∀ t : ℝ, 16 < |t| → ¬ Summable (fun n : ℕ => R (2 * (n + 1)) * t ^ (2 * (n + 1)))) := by sorry

end OMA.S_mo_119009_c2
