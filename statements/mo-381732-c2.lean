-- corrects: mo-381732
import Mathlib

/-!
Iterating projections to random halfspaces, https://mathoverflow.net/questions/381732
Credit: @pankajarm
fedja's remark in the comments, made quantitative: in `ℝ³`, written in the coordinates of the new orthonormal basis
(so `proj x = ∑ max(⟨x, uᵢ⟩, 0) uᵢ` is the coordinatewise positive part), for every `ε > 0` there are two vectors
of equal length with cosine of their angle above `1 - ε` whose projections are nonzero and orthogonal. So the
minimum dot product is not monotone along the process. This is a partial answer: the probability of such a basis
and the high-probability bound asked for are not covered.
-/

namespace OMA.S_mo_381732_c2

/-- Projection onto the cone of the (current) orthonormal basis, in its coordinates. -/
noncomputable def proj (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => max (x i) 0

/-- The dot product. -/
def dot (x y : Fin 3 → ℝ) : ℝ := ∑ i, x i * y i

theorem main : ∀ ε : ℝ, 0 < ε → ∃ x y : Fin 3 → ℝ,
    dot x x = dot y y ∧ (1 - ε) * dot x x < dot x y ∧
    proj x ≠ 0 ∧ proj y ≠ 0 ∧ dot (proj x) (proj y) = 0 := by sorry

end OMA.S_mo_381732_c2
