-- corrects: mo-289690
import Mathlib

/-!
MathOverflow 289690. Since no interval or weight is specified, ask whether
the equations guarantee orthogonality even if one may choose the common
weighted domain after seeing the solutions. A measure on ℝ incorporates
both the interval (by restriction) and the weight. We allow even singular
measures. The constant member of our example forces finite total mass
for any L² realization. Orthogonality requires integrable products.
-/

namespace OMA.S_mo_289690_c2

open MeasureTheory

def Solves (p : ℝ → ℝ) (n : ℕ) (y : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContDiff ℝ 2 y ∧ y 0 = a ∧ deriv y 0 = b ∧
    ∀ x, p x * deriv (deriv y) x - 2 * (n : ℝ) * deriv p x * deriv y x +
      2 * (n : ℝ) * (2 * (n : ℝ) + 1) * y x = 0

def Orthogonal (μ : Measure ℝ) (F : ℕ × Bool → ℝ → ℝ) : Prop :=
  (∀ i j, Integrable (fun x => F i x * F j x) μ) ∧
  ∀ i j, i ≠ j → (∫ x, F i x * F j x ∂μ) = 0

theorem main :
    ∃ (p : ℝ → ℝ) (F : ℕ × Bool → ℝ → ℝ),
      ContDiff ℝ 2 p ∧ (∀ x, 0 < p x) ∧
      (∀ n, Solves p n (F (n, false)) 0 1 ∧ Solves p n (F (n, true)) 1 0) ∧
      ∀ μ : Measure ℝ, μ ≠ 0 → ¬ Orthogonal μ F := by sorry

end OMA.S_mo_289690_c2
