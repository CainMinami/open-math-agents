-- corrects: mo-286160
import Mathlib

/-!
MathOverflow 286160. Fields are extended arbitrarily outside the neighborhood.
The little-o estimate includes the zero increment, where the residual is zero.
The last clause uses the pointwise quantifier order in the question. It does
not assert a common multiplier field for all base points.
-/
namespace OMA.S_mo_286160_c2

open Filter Asymptotics MeasureTheory
open scoped Topology

def NewtonAt {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (A : X → X →L[ℝ] Y) (x : X) : Prop :=
  (fun z => f z - f x - A z (z - x)) =o[𝓝 x] (fun z => z - x)

theorem main :
    (∀ {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (f : X → Y) (g : Y → Z) (A : X → X →L[ℝ] Y) (B : Y → Y →L[ℝ] Z) (x : X),
      NewtonAt f A x → NewtonAt g B (f x) →
      (fun z => f z - f x) =O[𝓝 x] (fun z => z - x) →
      (∃ C : ℝ, ∀ᶠ y in 𝓝 (f x), ‖B y‖ ≤ C) →
      NewtonAt (g ∘ f) (fun z => (B (f z)).comp (A z)) x) ∧
    (∃ (f g : ℝ → ℝ) (A B : ℝ → ℝ →L[ℝ] ℝ),
      NewtonAt f A 0 ∧ NewtonAt g B (f 0) ∧
      ¬ NewtonAt (g ∘ f) (fun z => (B (f z)).comp (A z)) 0) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
      ∃ F : Lp ℝ 2 μ → Lp ℝ 2 μ,
        (∀ u, ∀ᵐ w ∂μ, F u w = max (-1) (min 1 (u w))) ∧
        ∀ u, ∃ A, NewtonAt F A u) := by sorry

end OMA.S_mo_286160_c2
