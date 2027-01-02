-- corrects: mo-382553
import Mathlib

/-!
When is the cut locus a finite tree?, https://mathoverflow.net/questions/382553
Credit: @pankajarm
`main` computes the cut locus of every ellipse domain `x²/a² + y²/b² < 1`, `0 < b ≤ a`: for `b < a` it is the open
segment of the major axis with `|x| < (a² - b²)/a`, and for the disk `a = b` it is the centre alone. In both cases it is
a finite tree, and arbitrarily small smooth perturbations of the disk turn the point into a segment.
This is a partial answer: it settles ellipses only. The general perturbation theorem (Ionin and Pestov, Panov and
Petrunin) and domains with an infinite cut locus are not covered. The cut locus is the asker's: points of the domain
with two distinct nearest points on the topological boundary.
-/

namespace OMA.S_mo_382553_c2

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The points of `Ω` that have at least two nearest points on the boundary of `Ω`. -/
def cutLocus (Ω : Set Plane) : Set Plane :=
  {x ∈ Ω | ∃ z₁ ∈ frontier Ω, ∃ z₂ ∈ frontier Ω, z₁ ≠ z₂ ∧
    dist x z₁ = Metric.infDist x (frontier Ω) ∧ dist x z₂ = Metric.infDist x (frontier Ω)}

/-- The open domain bounded by the ellipse with semi-axes `a` and `b`. -/
def ellipse (a b : ℝ) : Set Plane := {x | x 0 ^ 2 / a ^ 2 + x 1 ^ 2 / b ^ 2 < 1}

theorem main : ∀ a b : ℝ, 0 < b →
    (b < a → cutLocus (ellipse a b) = {x | |x 0| < (a ^ 2 - b ^ 2) / a ∧ x 1 = 0}) ∧
    (b = a → cutLocus (ellipse a b) = {0}) := by sorry

end OMA.S_mo_382553_c2
