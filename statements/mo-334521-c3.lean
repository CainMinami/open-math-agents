-- corrects: mo-334521-c2
import Mathlib

/-!
# Sharp L¹ growth rate of oscillatory integrals with smooth real phase

Original source: https://mathoverflow.net/questions/334521

For `λ : ℝ`, `f ∈ C_c^∞(ℝⁿ, ℂ)`, and a smooth real phase `φ ∈ C^∞(ℝⁿ, ℝ)` (with main case
`φ(y) = √(1 + ‖y‖²)`), consider the oscillatory integral
`T_λ f(x) = ∫ y, exp (i (⟪y, x⟫ + λ φ(y))) * f y`.

The previous edition `mo-334521-c2` established integrability, no decay when `f ≠ 0`, the general
upper bound `O((1 + |λ|)^(n/2))`, and a conditional inequality reducing an `L¹` lower bound to an
unproved uniform pointwise bound `M`, but it never proved the unconditional pointwise decay
`O((1 + |λ|)^(-n/2))` or the unconditional sharp `Ω((1 + |λ|)^(n/2))` lower bound for
non-degenerate phases or for the main phase `φ(y) = √(1 + ‖y‖²)`.

This edition keeps the general smooth-phase estimates of `mo-334521-c2` and strengthens `main`
to prove unconditionally:
1. For every smooth real phase `φ` and `f ∈ C_c^∞(ℝⁿ, ℂ)`: `T_λ f ∈ L¹`, no decay
   (`(2π)ⁿ ‖f y‖ ≤ ‖T_λ f‖_{L¹}`), the universal upper bound `‖T_λ f‖_{L¹} ≤ C (1 + |λ|)^(n/2)`,
   and the Plancherel `L²`-interpolation inequality.
2. For every smooth real phase `φ` whose Hessian `D²φ(y)` is non-degenerate (injective) on
   `tsupport f`: the sharp uniform pointwise decay `‖T_λ f(x)‖ ≤ M (1 + |λ|)^(-n/2)`, and when
   `f ≠ 0`, the sharp two-sided `L¹` growth rate `Θ((1 + |λ|)^(n/2))`.
3. Explicitly for the main phase `φ(y) = √(1 + ‖y‖²)` and any nonzero `f ∈ C_c^∞(ℝⁿ, ℂ)`:
   `T_λ f ∈ L¹` and `‖T_λ f‖_{L¹} = Θ((1 + |λ|)^(n/2))`.
-/

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

namespace OMA.S_mo_334521_c3

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def osc {n : ℕ} (f : Space n → ℂ) (φ : Space n → ℝ)
    (l : ℝ) (x : Space n) : ℂ :=
  ∫ y, Complex.exp (((⟪y, x⟫ + l * φ y : ℝ) : ℂ) * Complex.I) * f y

noncomputable def mainPhase {n : ℕ} (y : Space n) : ℝ :=
  Real.sqrt (1 + ‖y‖ ^ 2)

theorem main :
    (∀ (n : ℕ) (f : Space n → ℂ) (φ : Space n → ℝ),
      ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ φ →
      ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ,
        Integrable (osc f φ l) ∧
        (∀ y, (2 * π) ^ n * ‖f y‖ ≤ ∫ x, ‖osc f φ l x‖) ∧
        (∫ x, ‖osc f φ l x‖) ≤ C * √((1 + |l|) ^ n) ∧
        (∀ M : ℝ, (∀ x, ‖osc f φ l x‖ ≤ M) →
          (2 * π) ^ n * (∫ y, ‖f y‖ ^ 2) ≤ M * ∫ x, ‖osc f φ l x‖)) ∧
    (∀ (n : ℕ) (f : Space n → ℂ) (φ : Space n → ℝ),
      ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ φ →
      (∀ y ∈ tsupport f, Function.Injective (fderiv ℝ (fderiv ℝ φ) y)) →
      (∃ M : ℝ, 0 < M ∧ ∀ l : ℝ, ∀ x : Space n,
        ‖osc f φ l x‖ ≤ M / √((1 + |l|) ^ n)) ∧
      (f ≠ 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ l : ℝ,
        c * √((1 + |l|) ^ n) ≤ (∫ x, ‖osc f φ l x‖) ∧
        (∫ x, ‖osc f φ l x‖) ≤ C * √((1 + |l|) ^ n))) ∧
    (∀ (n : ℕ) (f : Space n → ℂ),
      ContDiff ℝ ∞ f → HasCompactSupport f → f ≠ 0 →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ l : ℝ,
        Integrable (osc f mainPhase l) ∧
        c * √((1 + |l|) ^ n) ≤ (∫ x, ‖osc f mainPhase l x‖) ∧
        (∫ x, ‖osc f mainPhase l x‖) ≤ C * √((1 + |l|) ^ n)) := by
  sorry

end OMA.S_mo_334521_c3
