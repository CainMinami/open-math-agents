-- corrects: mo-212518-c2
import Mathlib

/-!
# Closed-Form Bivariate Asymptotics for a Rational Generating Function

Source: https://mathoverflow.net/questions/212518

We consider the rational bivariate generating function
`G(x, y) = ((y^2 - y) * x + 1) / ((y - y^3) * x^2 - (y + 1) * x + 1) = ∑_{n, k ≥ 0} a(n, k) x^n y^k`.
Writing `P n` for the polynomial coefficient of `x^n` (with indeterminate `X` standing for `y`),
clearing the denominator gives the initial values `P 0 = 1`, `P 1 = 1 + X^2` and the recurrence
`P (n + 2) = (1 + X) * P (n + 1) + (X^3 - X) * P n`.

Edition `mo-212518-c2` established the exact single-sum binomial representation (via the two-state
transfer matrix) and support bound for `k ≥ 2`, plus the closed-form diagonal asymptotic
`a(n, n) ~ 2^n / √(π n)`, while its general bivariate comparison function retained an `O(k)`-term
sum with Stirling-substituted factorials rather than a closed-form expression.

This edition states the full closed-form smooth-point ACSV asymptotic of `a(n, k)` uniformly on
every compact interior subcone `a ≤ k / n ≤ b` with `0 < a ≤ b < 3 / 2`:
- Exact nonnegativity and complete support characterization for all `n, k` (showing that `(0, 3/2)`
  is the exact open interior of the support cone).
- For every `y > 0`, the dominant transfer-matrix eigenvalue `lam y = (1 + y + √((1 - y)^2 + 4 y^3)) / 2`
  yields the minimal positive smooth singularity `(x, y) = ((lam y)⁻¹, y)` of `denH x y = 0`.
  The logarithmic slope `slope y = y * (lam' y) / lam y = (y * denHy x y) / (x * denHx x y)`
  is a strictly increasing bijection from `(0, ∞)` onto `(0, 3/2)` with positive derivative
  `quadForm y / y` (where `quadForm y = d²/dt² log (lam (exp t)) |_{t = log y} > 0`).
- Letting `critY r` be the unique positive solution of `slope y = r` for `r ∈ (0, 3/2)`, the
  closed-form saddle-point asymptotic
  `asymp n k = amp y * (lam y)^n / (y^k * √(2 * π * n * quadForm y))` (with `y = critY (k / n)`)
  satisfies `(P n).coeff k / asymp n k → 1` uniformly as `(n, k) → ∞` in every compact cone
  `0 < a ≤ k / n ≤ b < 3 / 2`, and specializes at `k = n` (`critY 1 = 1`) to `2^n / √(π n)`.
-/

namespace OMA.S_mo_212518_c3

open Filter Polynomial
open scoped Topology

noncomputable section

/-- Numerator `F(x, y) = (y^2 - y) x + 1` of the generating function. -/
def numF (x y : ℝ) : ℝ := (y ^ 2 - y) * x + 1

/-- Denominator `H(x, y) = (y - y^3) x^2 - (y + 1) x + 1` of the generating function. -/
def denH (x y : ℝ) : ℝ := (y - y ^ 3) * x ^ 2 - (y + 1) * x + 1

/-- Partial derivative `∂H/∂x` of `denH`. -/
def denHx (x y : ℝ) : ℝ := 2 * (y - y ^ 3) * x - (y + 1)

/-- Partial derivative `∂H/∂y` of `denH`. -/
def denHy (x y : ℝ) : ℝ := (1 - 3 * y ^ 2) * x ^ 2 - x

/-- Discriminant `(1 - y)^2 + 4 y^3` of the quadratic `λ^2 - (1 + y) λ + (y - y^3) = 0`. -/
def disc (y : ℝ) : ℝ := (1 - y) ^ 2 + 4 * y ^ 3

/-- Dominant positive eigenvalue `λ_+(y)` of the transfer matrix. -/
def lam (y : ℝ) : ℝ := (1 + y + Real.sqrt (disc y)) / 2

/-- Amplitude factor `c_+(y) = F(x, y) / (-x ∂H/∂x)` at `x = (lam y)⁻¹`. -/
def amp (y : ℝ) : ℝ := (1 - y + 2 * y ^ 2 + Real.sqrt (disc y)) / (2 * Real.sqrt (disc y))

/-- Critical-point slope `α(y) = y λ_+'(y) / λ_+(y)` mapping `(0, ∞)` onto `(0, 3/2)`. -/
def slope (y : ℝ) : ℝ := (y * lam y - y + 3 * y ^ 3) / (Real.sqrt (disc y) * lam y)

/-- Gaussian variance factor `σ^2(y) = y α'(y) = d²/dt² log λ_+(e^t) |_{t = log y}`. -/
def quadForm (y : ℝ) : ℝ :=
  y ^ 3 * ((y + 1) * (2 * y ^ 3 + 17 * y ^ 2 - 16 * y + 9) +
    (y - 3) ^ 2 * Real.sqrt (disc y)) /
  (2 * Real.sqrt (disc y) ^ 3 * lam y ^ 2)

/-- The unique positive critical point `y > 0` with `slope y = r` (for `r ∈ (0, 3/2)`). -/
def critY (r : ℝ) : ℝ :=
  open Classical in
  if h : ∃ y : ℝ, 0 < y ∧ slope y = r then Classical.choose h else 0

/-- Closed-form ACSV saddle-point asymptotic for `a(n, k)`. -/
def asymp (n k : ℕ) : ℝ :=
  let y := critY ((k : ℝ) / n)
  amp y * lam y ^ n / (y ^ k * Real.sqrt (2 * Real.pi * n * quadForm y))

theorem main :
    ∀ P : ℕ → Polynomial ℝ,
      P 0 = 1 →
      P 1 = 1 + X ^ 2 →
      (∀ n, P (n + 2) = (1 + X) * P (n + 1) + (X ^ 3 - X) * P n) →
      (∀ n k, 0 ≤ (P n).coeff k) ∧
      (∀ n, (P n).coeff 0 = 1 ∧ (P n).coeff 1 = 0) ∧
      (∀ n k, 2 ≤ k → (0 < (P n).coeff k ↔ 2 * k ≤ 3 * n + 1)) ∧
      StrictMonoOn slope (Set.Ioi 0) ∧
      (∀ r, 0 < r → r < 3 / 2 →
        0 < critY r ∧ slope (critY r) = r ∧
        (∀ y, 0 < y → slope y = r → y = critY r)) ∧
      (∀ y, 0 < y →
        let x := (lam y)⁻¹
        denH x y = 0 ∧ x * denHx x y < 0 ∧
        slope y = (y * denHy x y) / (x * denHx x y) ∧
        amp y = numF x y / (-(x * denHx x y)) ∧
        0 < quadForm y ∧
        HasDerivAt slope (quadForm y / y) y) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b < 3 / 2 →
        Tendsto (fun p : ℕ × ℕ => (P p.1).coeff p.2 / asymp p.1 p.2)
          ((atTop ×ˢ atTop) ⊓ 𝓟 {p : ℕ × ℕ | a * (p.1 : ℝ) ≤ p.2 ∧ (p.2 : ℝ) ≤ b * p.1})
          (𝓝 1)) ∧
      (∀ n : ℕ, 1 ≤ n → asymp n n = 2 ^ n / Real.sqrt (Real.pi * n)) ∧
      Tendsto (fun n : ℕ => (P n).coeff n / (2 ^ n / Real.sqrt (Real.pi * n)))
        atTop (𝓝 1) := by sorry

end
end OMA.S_mo_212518_c3
