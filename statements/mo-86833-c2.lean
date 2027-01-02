-- corrects: mo-86833
import Mathlib

/-!
# Measure-theoretic view of the Hardy-Littlewood circle method

Source: https://mathoverflow.net/questions/86833
Credit: @TeranUpchurch, @yhay81

The parent statement `mo-86833` had a vacuity loophole in its second conjunct: it
existentially quantified `Q : ℕ` with hypothesis `q ≤ Q` and `q ≠ 0`, allowing the
accepted proof to pick `Q = 0` and discharge the major-arc approximation vacuously.

This corrected edition removes the vacuity by stating the explicit, quantitative
major-arc approximation for every `k P q : ℕ` with `1 ≤ q`, every `a : ℤ`, and every
`β : ℝ`, alongside the exact Fourier-orthogonality identity:
1. `∫ α in (0 : ℝ)..1, (genFun P k α) ^ s * addChar (-α * n) = (reprCount s k P n : ℂ)`.
2. `‖genFun P k ((a : ℝ) / q + β) - (q : ℂ)⁻¹ * arithFactor k q a * archFactor P k β‖ ≤
    2 * (q : ℝ) + 4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ k * (q : ℝ)`.

Not covered: minor-arc bounds, singular series convergence, or asymptotic formulas for
Waring's problem.
-/

namespace OMA.S_mo_86833_c2

open MeasureTheory intervalIntegral

/-- The additive character `e(t) = exp(2 pi i t)`. -/
noncomputable def addChar (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- The Waring generating function `f(alpha) = sum_{1 <= x <= P} e(alpha x^k)`. -/
noncomputable def genFun (P k : ℕ) (α : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 P, addChar (α * (x : ℝ) ^ k)

/-- The complete exponential sum `S(q,a) = sum_{r mod q} e(a r^k / q)`: the discrete
arithmetic factor on the major arc at `a/q`. -/
noncomputable def arithFactor (k q : ℕ) (a : ℤ) : ℂ :=
  ∑ r ∈ Finset.range q, addChar ((a : ℝ) * (r : ℝ) ^ k / q)

/-- The archimedean factor `v(beta) = int_0^P e(beta gamma^k) dgamma`. -/
noncomputable def archFactor (P k : ℕ) (β : ℝ) : ℂ :=
  ∫ γ in (0 : ℝ)..P, addChar (β * γ ^ k)

/-- The number `R(n)` of representations of `n` as a sum of `s` positive `k`-th powers
with bases at most `P`. -/
noncomputable def reprCount (s k P n : ℕ) : ℕ :=
  Nat.card {t : Fin s → Finset.Icc 1 P // ∑ i, ((t i).val) ^ k = n}

theorem main :
    (∀ (k s P n : ℕ),
      ∫ α in (0 : ℝ)..1, (genFun P k α) ^ s * addChar (-α * n) =
        (reprCount s k P n : ℂ)) ∧
    (∀ (k P q : ℕ) (a : ℤ) (β : ℝ), 1 ≤ q →
      ‖genFun P k ((a : ℝ) / q + β) -
        (q : ℂ)⁻¹ * arithFactor k q a * archFactor P k β‖ ≤
        2 * (q : ℝ) + 4 * Real.pi * |β| * (k : ℝ) * (P : ℝ) ^ k * (q : ℝ)) := by
  sorry

end OMA.S_mo_86833_c2
