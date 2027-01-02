import OMAStatements.S_mo_149439

-- Reduction mo-149439.R1 of Extra regularity of Poisson problem having nonzero Neumann boundary condition in convex domain
-- Credit: @adavidzh

namespace OMA.R_mo_149439_R1
open OMA.S_mo_149439
open MeasureTheory Set
open scoped ENNReal

/-- First half. -/
def H1 : Prop :=
  ∀ (Ω : Set Plane), Ω.Nonempty → IsOpen Ω → Ω.Nonempty → Convex ℝ Ω →
      PiecewiseSmoothBoundary Ω →
      ∀ (f g u : Plane → ℝ) (U : Plane → Plane),
        MemLp f 2 (volume.restrict Ω) →
        HasBoundaryHalfDerivative Ω g →
        HasWeakL2Gradient Ω u U →
        HasWeakNeumannEquation Ω f g U →
        ∀ j : Fin 2, ∃ D : Plane → Plane, HasWeakL2Gradient Ω (fun x => U x j) D

/-- Second half. -/
def H2 : Prop :=
  ∀ (Ω : Set Plane), ¬ Ω.Nonempty → IsOpen Ω → Ω.Nonempty → Convex ℝ Ω →
      PiecewiseSmoothBoundary Ω →
      ∀ (f g u : Plane → ℝ) (U : Plane → Plane),
        MemLp f 2 (volume.restrict Ω) →
        HasBoundaryHalfDerivative Ω g →
        HasWeakL2Gradient Ω u U →
        HasWeakNeumannEquation Ω f g U →
        ∀ j : Fin 2, ∃ D : Plane → Plane, HasWeakL2Gradient Ω (fun x => U x j) D

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_149439.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro Ω
  by_cases hc : Ω.Nonempty
  · exact @h1 Ω hc
  · exact @h2 Ω hc

end OMA.R_mo_149439_R1
