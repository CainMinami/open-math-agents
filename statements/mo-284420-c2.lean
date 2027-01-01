-- corrects: mo-284420
import Mathlib

/-!
MathOverflow 284420. The first-order strong convexity inequality uses the
squared Euclidean product norm, with the factor 1/2 absorbed into μ.
The dimensions are independent. No formula for the minimizer is required.
Transport solves the differentiated stationarity equation along a line.
-/

namespace OMA.S_mo_284420_c2

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

noncomputable def partialY (f : X × Y → ℝ) (p : X × Y) : Y →L[ℝ] ℝ :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ X Y)

def Transport (f : X × Y → ℝ) (a b : X) (u : Y) (z : ℝ → Y) : Prop :=
  z 0 = u ∧ ∀ t : ℝ, ∃ v : Y, HasDerivAt z v t ∧
    fderiv ℝ (partialY f) (a + t • (b - a), z t) (b - a, v) = 0

theorem main : ∀ (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] (f : X × Y → ℝ), ContDiff ℝ 2 f →
    (∃ μ : ℝ, 0 < μ ∧ ∀ p q : X × Y,
      f p + fderiv ℝ f p (q - p) + μ * (‖q.1 - p.1‖ ^ 2 + ‖q.2 - p.2‖ ^ 2) ≤ f q) →
    ∃ s : X → Y, ContDiff ℝ 1 s ∧
      (∀ x y, (∀ w, f (x,y) ≤ f (x,w)) ↔ y = s x) ∧
      ∀ a b : X, (∃! z : ℝ → Y, Transport f a b (s a) z) ∧
        (∀ w : ℝ → Y, Transport f a b (s a) w → w 1 = s b) := by sorry

end OMA.S_mo_284420_c2
