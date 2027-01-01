-- corrects: mo-201370
import Mathlib

/-!
For MathOverflow 201370, view the equator orthographically along the moving
radius p. In the image plane through the origin normal to p, the two foci
are ±(north × p). The focal sum is constant even for the edge-on view.
By reciprocity the same distances measure the offsets of the two parallel
sight lines through the foci from each base point.
-/
namespace OMA.S_mo_201370_c2

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def view (p a : Space) : Space := a - inner ℝ p a • p

def focus (p : Space) : Space := !₂[-p 1, p 0, (0 : ℝ)]

theorem main : ∀ p : Space, ‖p‖ = 1 → 0 ≤ p 2 →
    inner ℝ p (focus p) = 0 ∧
    ∀ a : Space, ‖a‖ = 1 → a 2 = 0 →
      inner ℝ p (view p a) = 0 ∧
      dist (view p a) (focus p) + dist (view p a) (-focus p) = 2 := by sorry

end OMA.S_mo_201370_c2
