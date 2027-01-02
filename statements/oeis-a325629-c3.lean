-- corrects: oeis-a325629-c2
import Mathlib

/-!
# Analytic maximizer of the n-sphere degree function (OEIS A325629)

Source: https://oeis.org/A325629

The OEIS entry defines the surface measure of the unit `n`-sphere `S^n ⊂ ℝ^{n+1}` in units of
`(π / 180)^n` by the analytic function
`f(x) = (2 * π^((x + 1) / 2) / Γ((x + 1) / 2)) * (180 / π)^x` for `x > 0`,
with integer sequence `a(n) = ⌊f(n)⌋`. While the discrete maximum of `a(n)` at `n = 20626` is
stated as known in the entry, the asked question is to locate the maximizer `x₀ > 0` of the
analytic function `f(x)` near `64800 / π`.

Edition `oeis-a325629-c2` only defined `f` on `ℕ` and asserted `∀ n : ℕ, ⌊f(n)⌋₊ ≤ ⌊f(20626)⌋₊`,
omitting the analytic function on `(0, ∞)` and the determination of its continuous maximizer.
This edition restores the continuous function `f : ℝ → ℝ` on `(0, ∞)` and asserts that `f` has a
unique strict global maximizer `x₀ > 0`, is strictly increasing on `(0, x₀]` and strictly decreasing
on `[x₀, ∞)`, satisfies `deriv f x₀ = 0` and the exact digamma equation
`deriv (log ∘ Γ) ((x₀ + 1) / 2) = log (32400 / π)`, lies strictly below `64800 / π` within
`10⁻⁵` of `64800 / π` (and within `10⁻¹¹` of the leading asymptotic value
`64800 / π - π / 388800`), and recovers the discrete maximum of `⌊f(n)⌋₊` at `n = 20626`.
-/

namespace OMA.S_oeis_a325629_c3

open Real

/-- The analytic number of `x`-dimensional degrees in the unit `x`-sphere, given by
`f(x) = (2 * π^((x + 1) / 2) / Γ((x + 1) / 2)) * (180 / π)^x`. -/
noncomputable def f (x : ℝ) : ℝ :=
  (2 * π ^ ((x + 1) / 2) / Gamma ((x + 1) / 2)) * (180 / π) ^ x

/-- The analytic function `f` on `(0, ∞)` is unimodal with a unique strict global maximizer
`x₀ > 0`, characterized by `deriv f x₀ = 0` and
`deriv (log ∘ Gamma) ((x₀ + 1) / 2) = log (32400 / π)`, located strictly below `64800 / π`
within `10⁻⁵` of `64800 / π` and within `10⁻¹¹` of `64800 / π - π / 388800`.
In addition, the floored integer sequence `a(n) = ⌊f(n)⌋₊` (OEIS A325629) is maximized at
`n = 20626`. -/
theorem main :
    (∃ x₀ : ℝ,
      0 < x₀ ∧
      StrictMonoOn f (Set.Ioc 0 x₀) ∧
      StrictAntiOn f (Set.Ici x₀) ∧
      (∀ x : ℝ, 0 < x → x ≠ x₀ → f x < f x₀) ∧
      deriv f x₀ = 0 ∧
      deriv (fun t => log (Gamma t)) ((x₀ + 1) / 2) = log (32400 / π) ∧
      64800 / π - 1 / 100000 < x₀ ∧ x₀ < 64800 / π ∧
      |x₀ - (64800 / π - π / 388800)| < (1 : ℝ) / 10 ^ 11) ∧
    (∀ n : ℕ, ⌊f n⌋₊ ≤ ⌊f 20626⌋₊) := by
  sorry

end OMA.S_oeis_a325629_c3
