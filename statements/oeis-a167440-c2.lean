-- corrects: oeis-a167440
import Mathlib

/-!
OEIS A167440 (https://oeis.org/A167440), conjectures of Colin Barker.
The two-argument GegenbauerC is the zero-parameter limit of Cₖ^(t)(x)/t.
We start with the ordinary Gegenbauer recurrence and require convergence
explicitly. The generating function starts at index one and is stated
after clearing its denominator, whose constant term is -1.
-/

namespace OMA.S_oeis_a167440_c2

open Filter Topology PowerSeries

noncomputable def gegenbauer (t x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * t * x
  | k + 2 => (2 * (k + 1 + t) * x * gegenbauer t x (k + 1) -
      (k + 2 * t) * gegenbauer t x k) / (k + 2)

noncomputable def sample (n : ℕ) (t : ℝ) : ℝ :=
  5 * gegenbauer t (2 ^ (n - 1)) 5 / t

noncomputable def a (n : ℕ) : ℝ := limUnder (𝓝[≠] (0 : ℝ)) (sample n)

theorem main :
    (∀ n : ℕ, 1 ≤ n → Tendsto (sample n) (𝓝[≠] (0 : ℝ)) (𝓝 (a n))) ∧
    (∀ n : ℕ, 1 ≤ n → a n = 2 ^ n * (5 - 5 * 4 ^ n + 16 ^ n)) ∧
    (∀ n : ℕ, 4 ≤ n → a n = 42 * a (n - 1) - 336 * a (n - 2) + 512 * a (n - 3)) ∧
    PowerSeries.mk (fun n => if n = 0 then 0 else a n) *
      ((2 * X - 1) * (8 * X - 1) * (32 * X - 1)) =
      -2 * X * (256 * X ^ 2 + 320 * X + 1) := by sorry

end OMA.S_oeis_a167440_c2
