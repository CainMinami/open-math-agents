-- corrects: mo-394811
import Mathlib

/-!
# All-order difference equation for the Weber curve free energies

Source: https://mathoverflow.net/questions/394811
Credit: @Kay0k1, @yhay81

MathOverflow 394811 recalls that for the Weber (harmonic oscillator) spectral curve, the
topological recursion free energies `F_0(x) = (x^2 / 2) log x - 3 x^2 / 4`,
`F_1(x) = -(1 / 12) log x`, and `F_g(x) = B_{2g} / (2g (2g - 2)) x^{2 - 2g}` (`g ≥ 2`)
satisfy the all-order formal difference equation `F(x + h) - 2 F(x) + F(x - h) = log x`
for `F(x) = ∑_{g ≥ 0} h^{2g - 2} F_g(x)`.

The parent statement `mo-394811` only stated the first three orders (`n = 0, 1, 2`),
explicitly noting that the all-order statement (an identity for Bernoulli numbers) was not
proved.

This corrected edition defines the Weber free energy `F g x` for every genus `g : ℕ` using
Mathlib's `bernoulli`, and states the complete all-order difference equation at every `x > 0`:
1. At order `n = 0`: `iteratedDeriv 2 (F 0) x = Real.log x`.
2. At every order `n ≥ 1`:
   `∑ g ∈ Finset.range (n + 1), iteratedDeriv (2 * (n - g) + 2) (F g) x / ((2 * (n - g) + 2).factorial : ℝ) = 0`.

Not covered: topological recursion itself, shifted-variable normalizations, and new spectral
curves satisfying differential or difference equations.
-/

namespace OMA.S_mo_394811_c2

/-- Genus-`g` free energy of the Weber (harmonic oscillator) curve for every `g : ℕ`. -/
noncomputable def F : ℕ → ℝ → ℝ
  | 0, x => x ^ 2 / 2 * Real.log x - 3 * x ^ 2 / 4
  | 1, x => -(1 / 12) * Real.log x
  | g + 2, x =>
      (bernoulli (2 * (g + 2)) : ℝ) / ((2 * (g + 2) : ℝ) * (2 * (g + 2) - 2 : ℝ)) *
        x ^ (2 - 2 * ((g + 2 : ℕ) : ℤ))

theorem main : ∀ x : ℝ, 0 < x →
    iteratedDeriv 2 (F 0) x = Real.log x ∧
    ∀ n : ℕ, 1 ≤ n →
      ∑ g ∈ Finset.range (n + 1),
        iteratedDeriv (2 * (n - g) + 2) (F g) x /
          ((2 * (n - g) + 2).factorial : ℝ) = 0 := by
  sorry

end OMA.S_mo_394811_c2
