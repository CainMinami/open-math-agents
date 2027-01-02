-- corrects: mo-147183
import Mathlib

/-!
# Flatness of a plateau versus subsequent decay
https://mathoverflow.net/questions/147183

For a real even spectrum the sine integral vanishes, so the cosine integral
is the full Fourier transform in the convention of the question.

Measure the uniform error of a constant fit on [-R,R] in units of the
peak f(0). Compare it to the level reached within twice that radius.
Both quantities are invariant under positive amplitude and time rescaling.
For example, a zero within 2R forces error at least (1 - 1/√2)/2,
even with the best choice of the fitted constant.
-/
namespace OMA.S_mo_147183_c2

open MeasureTheory

noncomputable def ft (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ w : ℝ, g w * Real.cos (w * t)

theorem main : ∀ g : ℝ → ℝ, Integrable g → (∀ w, 0 ≤ g w) →
    (∀ w, g (-w) = g w) → 0 < ft g 0 →
    ∀ R c ε δ : ℝ, 0 < R → 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ t : ℝ, |t| ≤ R → |ft g t - c| ≤ ε * ft g 0) →
    (∃ s : ℝ, |s| ≤ 2 * R ∧ ft g s ≤ δ * ft g 0) →
    2 * (1 - 2 * ε) ^ 2 ≤ 1 + δ := by sorry

end OMA.S_mo_147183_c2
