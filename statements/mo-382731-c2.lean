-- corrects: mo-382731
import Mathlib

/-!
To what extent can I specify the angular defect at the vertices of a polyhedron?,
https://mathoverflow.net/questions/382731
Credit: @pankajarm
A comment claims that a polyhedron with four vertices of angular defect `π` must be a regular
tetrahedron. We show this is false. Every tetrahedron `ABCD` in `ℝ³` whose opposite edges are equal
(a disphenoid, `AB = CD`, `AC = BD`, `AD = BC`, `A ≠ B`) has all four angular defects `π`, because the
three face angles at each vertex are the three angles of one face. The explicit nondegenerate
disphenoid `(1,2,3), (1,-2,-3), (-1,2,-3), (-1,-2,3)` has `AB ≠ AC`, so it is not regular. This is a
partial answer: the question itself (prescribing vertices and defects together) is not covered.
-/

namespace OMA.S_mo_382731_c2

open EuclideanGeometry

/-- The face angles at each of the four vertices of `ABCD` sum to `π` (all defects equal `π`). -/
def AllDefectsPi (A B C D : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∠ B A C + ∠ C A D + ∠ D A B = Real.pi ∧ ∠ A B C + ∠ C B D + ∠ D B A = Real.pi ∧
    ∠ A C B + ∠ B C D + ∠ D C A = Real.pi ∧ ∠ A D B + ∠ B D C + ∠ C D A = Real.pi

theorem main :
    (∀ A B C D : EuclideanSpace ℝ (Fin 3), A ≠ B →
      dist A B = dist C D → dist A C = dist B D → dist A D = dist B C → AllDefectsPi A B C D) ∧
    (∃ A B C D : EuclideanSpace ℝ (Fin 3), AffineIndependent ℝ ![A, B, C, D] ∧
      AllDefectsPi A B C D ∧ dist A B ≠ dist A C) := by sorry

end OMA.S_mo_382731_c2
