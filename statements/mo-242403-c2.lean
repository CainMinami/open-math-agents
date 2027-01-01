-- corrects: mo-242403
import Mathlib

/-!
Do any of these integrals have closed forms in terms of special functions?, https://mathoverflow.net/questions/242403
Credit: @pankajarm
`main` proves two facts about the first three integrals of the question. (1) For every real `c` with `|c| < e` the function
`1 / (e^x - c x)` is integrable on `(0, ∞)` and its integral is the series `∑ c^n n! / (n+1)^(n+1)`, with the explicit
error bound `q^N / (1 - q)`, `q = |c| / e`, after `N` terms. The case `c = 1` is the definite integral of the first
integrand `1 / (e^x - x)`. (2) The second and third integrals are the same function up to a substitution: `F` is an
antiderivative of `1 / (x + log x)` at `x = e^(-t)` exactly when `t ↦ F (e^(-t))` is an antiderivative of
`1 / (t e^t - 1)` at `t`, for every `t` with `t e^t ≠ 1`.
This is a partial answer: (1) is a series for a definite integral, not a closed form of the antiderivative. Whether the
antiderivatives can be expressed by known special functions is left open, and the fourth integral is not treated.
-/

namespace OMA.S_mo_242403_c2

open MeasureTheory Set

theorem main :
    (∀ c : ℝ, |c| < Real.exp 1 →
      IntegrableOn (fun x : ℝ => 1 / (Real.exp x - c * x)) (Ioi 0) ∧
      HasSum (fun n : ℕ => c ^ n * (n.factorial : ℝ) / ((n : ℝ) + 1) ^ (n + 1))
        (∫ x in Ioi (0 : ℝ), 1 / (Real.exp x - c * x)) ∧
      ∀ N : ℕ, |(∫ x in Ioi (0 : ℝ), 1 / (Real.exp x - c * x)) -
          ∑ n ∈ Finset.range N, c ^ n * (n.factorial : ℝ) / ((n : ℝ) + 1) ^ (n + 1)| ≤
        (|c| / Real.exp 1) ^ N / (1 - |c| / Real.exp 1)) ∧
    (∀ (F : ℝ → ℝ) (t : ℝ), t * Real.exp t ≠ 1 →
      (HasDerivAt F (1 / (Real.exp (-t) + Real.log (Real.exp (-t)))) (Real.exp (-t)) ↔
        HasDerivAt (fun s => F (Real.exp (-s))) (1 / (t * Real.exp t - 1)) t)) := by sorry

end OMA.S_mo_242403_c2
