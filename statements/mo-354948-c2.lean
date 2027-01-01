-- corrects: mo-354948
import Mathlib

/-!
For MathOverflow 354948 take n = 1, T = 2 and the matrix diag(-a, a).
Positivity gives signature (-,+) and distinct characteristic speeds ±1.
We rule out even arbitrary L² fields in place of the two weak derivatives
on the interior. Thus no H¹ solution can exist, even before imposing zero past.
-/
namespace OMA.S_mo_354948_c2

open MeasureTheory
open scoped ContDiff

abbrev Plane := ℝ × ℝ
def Domain : Set Plane := Set.Ioo 0 2 ×ˢ (Set.univ : Set ℝ)

theorem main :
    let μ := volume.restrict Domain
    ∃ a F : Plane → ℝ,
      (∀ z : Plane, 0 < a z) ∧ MemLp a 2 μ ∧ MemLp F 2 μ ∧
      HasCompactSupport F ∧ tsupport F ⊆ Domain ∧
      ¬ ∃ ut ux : Plane → ℝ,
        MemLp ut 2 μ ∧ MemLp ux 2 μ ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Domain →
          (∫ z, a z * (-ut z * (fderiv ℝ φ z) (1,0) +
            ux z * (fderiv ℝ φ z) (0,1)) + F z * φ z ∂μ) = 0 := by
  sorry

end OMA.S_mo_354948_c2
