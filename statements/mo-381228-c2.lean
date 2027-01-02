-- corrects: mo-381228
import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_381228_c2

/-- MathOverflow 381228, order-two Gaussian chaos. The coordinates are independent
standard real Gaussians. Every finitely supported coefficient array is covered by
some dimension n, including diagonal terms and without a centering assumption.
Raising the norm bound to the power 2k gives a factor C^k for an absolute C. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (a : Fin n → Fin n → ℝ),
      ∫ ω, |∑ i, ∑ j, a i j * ω i * ω j| ^ (2 * k)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
        ≤ C ^ k * (k : ℝ) ^ (2 * k) *
          (∫ ω, |∑ i, ∑ j, a i j * ω i * ω j| ^ 2
            ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ^ k := by
  sorry

end OMA.S_mo_381228_c2
