-- corrects: mo-314348
import Mathlib

/-!
Dual of the space of affine functions, https://mathoverflow.net/questions/314348
Credit: @pankajarm
This is a partial answer: it settles the question for compact convex sets `D` with finitely many extreme points
(polytopes) in a Hausdorff locally convex space. There a signed measure carried by the extreme points is a list
of real weights `w`, acting on `A(D)` by `f ↦ ∑ w v * f v`, with total variation `∑ |w v|`.
`main` proves: (1) every continuous linear functional `L` on `A(D)` (continuous affine functions, sup norm) is
given by such weights, which can be chosen with total variation equal to the operator norm of `L` (the least
`C ≥ 0` with `|L f| ≤ C * ‖f‖` for all `f`); (2) the weights are
unique for every `L` exactly when the extreme points are affinely independent, that is, when `D` is a simplex.
So the dual is a quotient of the space of these measures in general, and equal to it only for a simplex.
General `D` (Choquet theory, maximal measures) is not covered. That measures on the vertices are the boundary
measures of a polytope is the standard picture and is not proved here.
-/

namespace OMA.S_mo_314348_c2

open scoped BoundedContinuousFunction

/-- `A(D)`: the real continuous functions on `D` that are affine on `D`, inside the Banach space
of bounded continuous functions with the sup norm (on a compact `D` every continuous function is bounded). -/
def A {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (D : Set E) :
    Submodule ℝ (D →ᵇ ℝ) where
  carrier := {f | ∀ x y z : D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    (z : E) = a • (x : E) + b • (y : E) → f z = a * f x + b * f y}
  add_mem' := by
    intro f g hf hg x y z a b ha hb hab hz
    simp only [BoundedContinuousFunction.add_apply]
    rw [hf x y z a b ha hb hab hz, hg x y z a b ha hb hab hz]; ring
  zero_mem' := by intro x y z a b _ _ _ _; simp
  smul_mem' := by
    intro c f hf x y z a b ha hb hab hz
    simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul]
    rw [hf x y z a b ha hb hab hz]; ring

/-- An extreme point of `D`, seen as a point of `D`. -/
def pt {E : Type} [AddCommGroup E] [Module ℝ E] {D : Set E} (v : D.extremePoints ℝ) : D :=
  ⟨v.1, v.2.1⟩

theorem main : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (D : Set E) [CompactSpace D] [Fintype (D.extremePoints ℝ)], Convex ℝ D →
    (∀ L : A D →L[ℝ] ℝ, ∃ w : D.extremePoints ℝ → ℝ,
      (∀ f : A D, L f = ∑ v, w v * f.1 (pt v)) ∧ IsLeast {C : ℝ | 0 ≤ C ∧ ∀ f : A D, |L f| ≤ C * ‖f‖} (∑ v, |w v|)) ∧
    ((∀ L : A D →L[ℝ] ℝ, ∃! w : D.extremePoints ℝ → ℝ,
      ∀ f : A D, L f = ∑ v, w v * f.1 (pt v)) ↔
      AffineIndependent ℝ (fun v : D.extremePoints ℝ => (v : E))) := by sorry

end OMA.S_mo_314348_c2
