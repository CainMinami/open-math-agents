-- corrects: mo-129138
import Mathlib

/-!
MathOverflow 129138. The parameters are real Taylor coefficients subject to
a radius condition and uniform separation tests on finite Taylor polynomials.
Functions are identified on the open disk. The constant and linear terms
encode f(0) = 0 and f'(0) > 0.
-/
namespace OMA.S_mo_129138_c2

open Set Metric Filter
noncomputable section

def disk := ball (0 : ℂ) 1

def series (a : ℕ → ℝ) := FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))

def poly (a : ℕ → ℝ) (N : ℕ) (z : ℂ) := ∑ n ∈ Finset.range N, (a n : ℂ) * z ^ n

def normalized (a : ℕ → ℝ) : Prop := a 0 = 0 ∧ 0 < a 1 ∧ ∀ n, 0 ≤ a n

def parameter (a : ℕ → ℝ) : Prop :=
  normalized a ∧ 1 ≤ (series a).radius ∧
  ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N in atTop, ∀ z w : ℂ, ‖z‖ ≤ r → ‖w‖ ≤ r → ε ≤ dist z w →
      δ ≤ dist (poly a N z) (poly a N w)

def represents (a : ℕ → ℝ) (f : ℂ → ℂ) : Prop :=
  normalized a ∧ HasFPowerSeriesOnBall f (series a) 0 1 ∧ InjOn f disk

def realSum (a : ℕ → ℝ) (x : ℝ) := ∑' n, a n * x ^ n

theorem main :
    (∀ a, parameter a ↔ ∃ f, represents a f) ∧
    (∀ a b f g, represents a f → represents b g → (EqOn f g disk ↔ a = b)) ∧
    ∀ a f, represents a f →
      DifferentiableOn ℂ f disk ∧ f 0 = 0 ∧ HasDerivAt f (a 1 : ℂ) 0 ∧
      StrictMonoOn (realSum a) (Ioo (-1) 1) ∧
      (∀ y : ℝ, (y : ℂ) ∈ f '' disk ↔ y ∈ realSum a '' Ioo (-1) 1) ∧
      (Summable a → ∀ y : ℝ, (y : ℂ) ∈ f '' disk ↔
        y ∈ Ioo (∑' n, a n * (-1 : ℝ) ^ n) (∑' n, a n)) ∧
      (Bornology.IsBounded (f '' disk) ↔ Summable a) ∧
      ((∀ y : ℝ, 0 ≤ y → (y : ℂ) ∈ f '' disk) ↔ ¬ Summable a) ∧
      ((¬ Summable a) ↔ Tendsto (realSum a) (nhdsWithin 1 (Iio 1)) atTop) := by sorry

end
end OMA.S_mo_129138_c2
