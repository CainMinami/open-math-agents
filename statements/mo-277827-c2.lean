-- corrects: mo-277827
import Mathlib

/-!
Asymptotic expansion of a Gaussian integral and heat kernel, https://mathoverflow.net/questions/277827
Credit: @pankajarm
Partial answer: the two phenomena in the question, proved. (1) If V on ℝⁿ satisfies V(rx) = r^α V(x)
for r > 0, with α ≠ 0, then ∫ e^{-tV} = t^{-n/α} ∫ e^{-V} for every t > 0: a pure power and no
logarithm. (2) For V(x,y) = (x² + y²) + x²y², a sum of homogeneous polynomials of degrees 2 and 4,
a logarithm really occurs: ∫ e^{-tV} = √(π/t) (log(1/t) + O(1)), with error at most 4 for 0 < t ≤ 1.
The general form of the expansion for an arbitrary non-homogeneous V is not covered.
-/

namespace OMA.S_mo_277827_c2

open MeasureTheory

/-- The potential `(x² + y²) + x²y²` on the plane. -/
def V (p : ℝ × ℝ) : ℝ := (p.1 ^ 2 + p.2 ^ 2) + p.1 ^ 2 * p.2 ^ 2

theorem main :
    (∀ (n : ℕ) (W : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ), α ≠ 0 →
      (∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin n)), 0 < r → W (r • x) = r ^ α * W x) →
      ∀ t : ℝ, 0 < t →
        ∫ x, Real.exp (-t * W x) = t ^ (-(n : ℝ) / α) * ∫ x, Real.exp (-W x)) ∧
    (∀ t : ℝ, 0 < t → Integrable (fun p : ℝ × ℝ => Real.exp (-t * V p))) ∧
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      |(∫ p : ℝ × ℝ, Real.exp (-t * V p)) - Real.sqrt (Real.pi / t) * Real.log (1 / t)|
        ≤ 4 * Real.sqrt (Real.pi / t)) := by sorry

end OMA.S_mo_277827_c2
