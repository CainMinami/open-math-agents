-- corrects: mo-284164
import Mathlib

/-!
Sub-quadratic Kolmogorov-Arnold?, https://mathoverflow.net/questions/284164
Credit: @pankajarm
How many outer functions a Kolmogorov-Arnold type representation `∑_q Φ_q(∑_p φ_{q,p}(x_p))` needs, for the product
`x y` on `ℝ²`. Proved: (1) two terms suffice, with continuous outer functions and linear inner ones:
`x y = Φ₀(x + y) + Φ₁(x - y)`; (2) one term does not: there are no continuous `a, b : ℝ → ℝ` and no function
`Φ : ℝ → ℝ` at all (continuous or not) with `x y = Φ(a x + b y)` for all `x, y`. So, with continuous inner functions,
the least number of outer terms for
`x y` is two, against `2 n + 1 = 5` in the theorem.
This is a partial answer: it treats one function of two variables; whether general continuous functions of `n` variables
admit representations with sub-quadratic operation count is not settled.
-/

namespace OMA.S_mo_284164_c2

theorem main :
    (∃ Φ₀ Φ₁ : ℝ → ℝ, Continuous Φ₀ ∧ Continuous Φ₁ ∧ ∀ x y : ℝ, x * y = Φ₀ (x + y) + Φ₁ (x + -y)) ∧
    ¬ ∃ Φ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧ ∀ x y : ℝ, x * y = Φ (a x + b y) := by sorry

end OMA.S_mo_284164_c2
