-- corrects: mo-186445
import Mathlib

/-!
MathOverflow 186445, https://mathoverflow.net/questions/186445

Write D = sym(Du) for the rate of deformation (the source's -A).
An infinitesimal material line w obeys the linearized particle equation
w' = Du(x) w at the instant under consideration, taken to be time zero.
The first equivalence interprets positive definiteness of A as instantaneous
shortening in every direction. The second treats the displayed tensor -A.
We use squared length, which has the same rate sign at nonzero length.
-/

namespace OMA.S_mo_186445_c2

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def strain (u : Space → Space) (x v z : Space) : ℝ :=
  (inner ℝ (fderiv ℝ u x v) z + inner ℝ v (fderiv ℝ u x z)) / 2

def materialLine (u : Space → Space) (x : Space) (w : ℝ → Space) : Prop :=
  w 0 ≠ 0 ∧ HasDerivAt w (fderiv ℝ u x (w 0)) 0

theorem main : ∀ (u : Space → Space) (x : Space), DifferentiableAt ℝ u x →
    ((∀ v : Space, v ≠ 0 → 0 < -strain u x v v) ↔
      ∀ w : ℝ → Space, materialLine u x w → deriv (fun t => ‖w t‖ ^ 2) 0 < 0) ∧
    ((∀ v : Space, v ≠ 0 → 0 < strain u x v v) ↔
      ∀ w : ℝ → Space, materialLine u x w → 0 < deriv (fun t => ‖w t‖ ^ 2) 0) := by sorry

end OMA.S_mo_186445_c2
