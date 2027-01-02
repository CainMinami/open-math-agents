-- corrects: mo-134218
import Mathlib

namespace OMA.S_mo_134218_c2

open MeasureTheory Filter
open scoped Topology Asymptotics ENNReal
noncomputable section

/-- The two coordinates represent the same function modulo Lebesgue null sets.
The inherited product norm is the maximum of the two norms. -/
def intersection : Submodule ℝ
    (Lp ℝ 1 (volume : Measure ℝ) × Lp ℝ 2 (volume : Measure ℝ)) where
  carrier := {u | ⇑u.1 =ᵐ[volume] ⇑u.2}
  zero_mem' := (Lp.coeFn_zero ℝ 1 volume).trans (Lp.coeFn_zero ℝ 2 volume).symm
  add_mem' := by
    intro u v hu hv
    change ⇑u.1 =ᵐ[volume] ⇑u.2 at hu
    change ⇑v.1 =ᵐ[volume] ⇑v.2 at hv
    exact (Lp.coeFn_add u.1 v.1).trans
      ((EventuallyEq.add hu hv).trans (Lp.coeFn_add u.2 v.2).symm)
  smul_mem' := by
    intro c u hu
    change ⇑u.1 =ᵐ[volume] ⇑u.2 at hu
    refine (Lp.coeFn_smul c u.1).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c u.2).symm)
    filter_upwards [hu] with x hx
    simp [hx]

abbrev X := ↥intersection

def Estimated (A : X → X) : Prop :=
  ∀ u, ‖(A u).val.1‖ ≤ Real.exp ‖u.val.1‖ * ‖u.val.2‖ ∧
       ‖(A u).val.2‖ ≤ Real.exp ‖u.val.1‖ * ‖u.val.2‖

/-- https://mathoverflow.net/questions/134218
Real Banach space definitions and their application to the coefficient as a
function of u with output variable ξ. The given estimates alone leave open
both analytic dependence and failure of differentiability at zero. -/
theorem main :
    (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : E → F) (x : E),
      (DifferentiableAt ℝ f x ↔ ∃ D : E →L[ℝ] F,
        (fun h => f (x + h) - f x - D h) =o[𝓝 0] (fun h : E => h)) ∧
      (AnalyticAt ℝ f x ↔ ∃ p : FormalMultilinearSeries ℝ E F, ∃ r : ℝ≥0∞,
        0 < r ∧ r ≤ p.radius ∧ ∀ h ∈ Metric.eball (0 : E) r,
          HasSum (fun n => p n (fun _ => h)) (f (x + h)))) ∧
    CompleteSpace X ∧
    (∃ A : X → X, Estimated A ∧ ∀ u, AnalyticAt ℝ A u) ∧
    (∃ A : X → X, Estimated A ∧ Continuous A ∧
      ¬ DifferentiableAt ℝ A 0 ∧ ¬ AnalyticAt ℝ A 0) := by
  sorry

end
end OMA.S_mo_134218_c2
