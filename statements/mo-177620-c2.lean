-- corrects: mo-177620
import Mathlib

/-! MathOverflow 177620. A Hausdorff locally convex algebra extension would
require a continuous quotient map from the operator-norm algebra. We rule
this out even for arbitrary Hausdorff targets. Equality of images specifies
exactly the Schatten cosets, independently of any choice of quotient model. -/
namespace OMA.S_mo_177620_c2

abbrev Ops (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H →L[ℂ] H

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def rankAtMost (n : ℕ) : Set (Ops H) :=
  {A | Module.rank ℂ (LinearMap.range A.toLinearMap) ≤ (n : Cardinal)}

/-- Schatten membership via summability of powers of approximation numbers. -/
def Schatten (p : ℝ) (A : Ops H) : Prop :=
  Summable fun n : ℕ => Metric.infDist A (rankAtMost n) ^ p

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H],
    Cardinal.aleph0 ≤ Module.rank ℂ H →
    ∀ p : ℝ, 2 ≤ p → ∀ (Q : Type) [TopologicalSpace Q] [T2Space Q]
      (q : Ops H → Q), Continuous q →
      ¬ (∀ A B : Ops H, q A = q B ↔ Schatten p (A - B)) := by sorry

end OMA.S_mo_177620_c2
