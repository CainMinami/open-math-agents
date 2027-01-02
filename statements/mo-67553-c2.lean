-- corrects: mo-67553
import Mathlib

/-!
MathOverflow 67553 asks for a broader pattern. A partial linear observation can
be specified by its graph, allowing domain restrictions such as differentiability
or integrability. Knowing two centered observations makes observing the centered
product equivalent to observing the mixed increment, with an explicit shift.
The derivative kills the mixed increment, while expectation kills both linear terms.
-/
namespace OMA.S_mo_67553_c2
open MeasureTheory

def LinearGraph {X : Type} (T : (X → ℝ) → ℝ → Prop) : Prop :=
  ∀ {u v : X → ℝ} {r s : ℝ}, T u r → T v s → ∀ c : ℝ,
    T (fun x => u x + c * v x) (r + c * s)

theorem main :
    (∀ (X : Type) (T : (X → ℝ) → ℝ → Prop), LinearGraph T →
      ∀ (f g : X → ℝ) (a b p q k : ℝ),
      T (fun x => f x - a) p → T (fun x => g x - b) q →
      (T (fun x => (f x - a) * (g x - b)) k ↔
       T (fun x => f x * g x - a * b) (k + a * q + b * p))) ∧
    (∀ (f g : ℝ → ℝ) (x p q : ℝ), HasDerivAt f p x → HasDerivAt g q x →
      HasDerivAt (fun y => f y * g y) (f x * q + g x * p) x) ∧
    (∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (f g : X → ℝ), Integrable f μ → Integrable g μ →
      Integrable (fun x => f x * g x) μ →
      (∫ x, (f x - ∫ y, f y ∂μ) * (g x - ∫ y, g y ∂μ) ∂μ) =
        (∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)) := by sorry

end OMA.S_mo_67553_c2
