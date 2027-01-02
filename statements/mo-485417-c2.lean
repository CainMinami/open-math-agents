-- corrects: mo-485417
import Mathlib

/-!
Alexandrov's approximation, https://mathoverflow.net/questions/485417
Credit: @pankajarm
Polyhedral approximation for surfaces given as boundaries of convex bodies in `ℝ³`. Let `K` be compact and convex with
`0` in its interior and `ε > 0`. Then finitely many points on the surface `∂K` have a convex hull `P` (a convex
polyhedron) with `P ⊆ K ⊆ (1+ε) P`, and there are maps `f : ∂K → ∂P`, `g : ∂P → ∂K` moving each point `x` by at most
`ε ‖x‖`, where `f` does not increase the intrinsic (length) distance and `g` increases it by a factor at most `1+ε`.
(The proof takes nearest-point projections.) This is a partial answer: Alexandrov's theorem for abstract nonnegatively
curved surfaces is not covered (realizing those as convex surfaces uses it, as Petrunin remarks), nor are the curvature
of `∂P` and a Gromov-Hausdorff bound for the intrinsic metrics derived here.
-/

namespace OMA.S_mo_485417_c2

open Set Pointwise

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Intrinsic distance in `S`: infimum of lengths of continuous curves in `S` from `x` to `y` (`⊤` if there is none). -/
noncomputable def intrinsicDist (S : Set E3) (x y : E3) : ENNReal :=
  ⨅ γ : {γ : ℝ → E3 // ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) S ∧ γ 0 = x ∧ γ 1 = y},
    eVariationOn γ.1 (Icc 0 1)

theorem main : ∀ K : Set E3, IsCompact K → Convex ℝ K → (0 : E3) ∈ interior K → ∀ ε : ℝ, 0 < ε →
    ∃ F : Set E3, F.Finite ∧ F ⊆ frontier K ∧ (0 : E3) ∈ interior (convexHull ℝ F) ∧
      convexHull ℝ F ⊆ K ∧ K ⊆ (1 + ε) • convexHull ℝ F ∧
      ∃ f g : E3 → E3, MapsTo f (frontier K) (frontier (convexHull ℝ F)) ∧
        MapsTo g (frontier (convexHull ℝ F)) (frontier K) ∧
        (∀ x ∈ frontier K, ‖f x - x‖ ≤ ε * ‖x‖) ∧ (∀ x ∈ frontier (convexHull ℝ F), ‖g x - x‖ ≤ ε * ‖x‖) ∧
        (∀ x ∈ frontier K, ∀ y ∈ frontier K,
          intrinsicDist (frontier (convexHull ℝ F)) (f x) (f y) ≤ intrinsicDist (frontier K) x y) ∧
        (∀ x ∈ frontier (convexHull ℝ F), ∀ y ∈ frontier (convexHull ℝ F),
          intrinsicDist (frontier K) (g x) (g y) ≤
            ENNReal.ofReal (1 + ε) * intrinsicDist (frontier (convexHull ℝ F)) x y) := by sorry

end OMA.S_mo_485417_c2
