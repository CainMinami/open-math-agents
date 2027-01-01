-- corrects: mo-413403
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic

/-!
# Uniqueness from samples of translates of a kernel

Source: https://mathoverflow.net/questions/413403
The question asks for general sufficient conditions beyond exponential type.
The first edition considers a single exponential, whose translates are
all proportional. This edition gives a shift criterion and a family of
kernels of the form exp(A z^2 + B z) h(z), where A is real and nonzero
and h has real period d and no zeros on the interval.

The conclusions hold even for continuous kernels under the stated conditions.
In particular they apply to entire kernels. Take Lebesgue measure and d = 1
for the original sampling problem. Vanishing at nonnegative integers alone
suffices. The result permits arbitrary real intervals, integrable complex
densities and Borel measures on the real line.
-/

namespace OMA.S_mo_413403_c2

open MeasureTheory Set

/-- An exponential quadratic with a periodic factor h. -/
noncomputable def quadraticKernel (A : ℝ) (B : ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (A * z ^ 2 + B * z) * h z

theorem main :
    (∀ (lo hi : ℝ) (μ : Measure ℝ) (f : ℝ → ℂ), IntegrableOn f (Icc lo hi) μ →
      ∀ g : ℂ → ℂ, Continuous g → (∀ t ∈ Icc lo hi, g t ≠ 0) →
      ∀ (d : ℝ) (u : ℝ → ℝ), Continuous u → InjOn u (Icc lo hi) →
      ∀ r : ℝ, r ≠ 0 → (∀ t, u (t - d) = r * u t) →
      ∀ b : ℂ, b ≠ 0 → (∀ t : ℝ, g (t - (d : ℂ)) = b * (u t : ℂ) * g t) →
      (∀ n : ℕ, (∫ t in Icc lo hi, g ((t : ℂ) - n * (d : ℂ)) * f t ∂μ) = 0) →
      ∀ z : ℂ, (∫ t in Icc lo hi, g ((t : ℂ) - z) * f t ∂μ) = 0) ∧
    (∀ (lo hi : ℝ) (μ : Measure ℝ) (f : ℝ → ℂ), IntegrableOn f (Icc lo hi) μ →
      ∀ (A d : ℝ) (B : ℂ) (h : ℂ → ℂ), A ≠ 0 → d ≠ 0 → Continuous h →
      (∀ t ∈ Icc lo hi, h t ≠ 0) → (∀ z, h (z - (d : ℂ)) = h z) →
      (∀ n : ℕ, (∫ t in Icc lo hi, quadraticKernel A B h (t - n * (d : ℂ)) * f t ∂μ) = 0) →
      ∀ z : ℂ, (∫ t in Icc lo hi, quadraticKernel A B h (t - z) * f t ∂μ) = 0) := by
  sorry

end OMA.S_mo_413403_c2
