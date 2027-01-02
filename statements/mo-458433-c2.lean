-- corrects: mo-458433
import Mathlib

/-!
Distribution of waiting time conditioned on a fixed time length
https://mathoverflow.net/questions/458433
Credit: @pankajarm

This is a partial answer: closed formulas for the expectation and the variance of the numbers `N(A)` and
`N(B)` of products wrapped by time `T`, when `A` (rate `a`) and `B` (rate `b`) alternate, starting with `A`.
As in the question, the law is given by iterated convolutions: `tail k a b T` is the probability that the
first `k` jobs are finished by time `T`, i.e. the `k`-fold convolution of `a e^{-as}, b e^{-bs}, a e^{-as}, ...`
integrated over `[0, T]`, so `P(N(A) ≥ n) = tail (2n-1)` for `n ≥ 1` and `P(N(B) ≥ n) = tail (2n)`.
`main` proves that for `a, b > 0` and `T ≥ 0` the resulting `pmfA`, `pmfB` are probability mass functions
with the stated means and variances.
Random variables are not constructed (the convolution formula is the starting point). A closed form of
the mass functions and the law of `X₁, X₂, ...` given the counts are not covered.
-/

namespace OMA.S_mo_458433_c2

open Real

/-- Probability that `k` alternating exponential jobs (rates `a, b, a, ...`) are finished by time `T`. -/
noncomputable def tail : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | k + 1, a, b, T => ∫ s in (0:ℝ)..T, a * exp (-(a * s)) * tail k b a (T - s)

/-- `P(N(A) = n) = P(N(A) ≥ n) - P(N(A) ≥ n + 1)`. -/
noncomputable def pmfA (a b T : ℝ) (n : ℕ) : ℝ :=
  (if n = 0 then 1 else tail (2 * n - 1) a b T) - tail (2 * n + 1) a b T

/-- `P(N(B) = n) = P(N(B) ≥ n) - P(N(B) ≥ n + 1)`. -/
noncomputable def pmfB (a b T : ℝ) (n : ℕ) : ℝ := tail (2 * n) a b T - tail (2 * n + 2) a b T

noncomputable def meanA (a b T : ℝ) : ℝ :=
  a * b * T / (a + b) + a^2 * (1 - exp (-((a + b) * T))) / (a + b)^2

noncomputable def meanB (a b T : ℝ) : ℝ :=
  a * b * T / (a + b) - a * b * (1 - exp (-((a + b) * T))) / (a + b)^2

noncomputable def varA (a b T : ℝ) : ℝ :=
  let e := exp (-((a + b) * T))
  (a * b * (a + b) * (a^2 + b^2) * T + 4 * a^3 * b * (a + b) * T * e - a^4 * e^2
    + a^2 * (a - b) * (a + 3 * b) * e + a^2 * b * (3 * b - 2 * a)) / (a + b)^4

noncomputable def varB (a b T : ℝ) : ℝ :=
  let e := exp (-((a + b) * T))
  (a * b * (a + b) * (a^2 + b^2) * T - 4 * a^2 * b^2 * (a + b) * T * e - a^2 * b^2 * e^2
    + a * b * (a - b)^2 * e - a * b * (a^2 - 3 * a * b + b^2)) / (a + b)^4

theorem main : ∀ a b T : ℝ, 0 < a → 0 < b → 0 ≤ T →
    ((∀ n, 0 ≤ pmfA a b T n) ∧ HasSum (pmfA a b T) 1 ∧
      HasSum (fun n : ℕ => n * pmfA a b T n) (meanA a b T) ∧
      HasSum (fun n : ℕ => (n - meanA a b T)^2 * pmfA a b T n) (varA a b T)) ∧
    ((∀ n, 0 ≤ pmfB a b T n) ∧ HasSum (pmfB a b T) 1 ∧
      HasSum (fun n : ℕ => n * pmfB a b T n) (meanB a b T) ∧
      HasSum (fun n : ℕ => (n - meanB a b T)^2 * pmfB a b T n) (varB a b T)) := by sorry

end OMA.S_mo_458433_c2
