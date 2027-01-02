-- corrects: arxiv-2208.12912
import Mathlib

/-!
Two Sufficient Conditions for a Polyhedron to be (Locally) Rupert, https://arxiv.org/abs/2208.12912
(Evan J. Scott).

Question: a convex polyhedron is Rupert if, for two orientations of it, the shadow (orthogonal projection to
the plane) of the first fits, after a translation, in the interior of the shadow of the second. "There is
an open conjecture that every convex polyhedron is Rupert."

Partial answer: `main` proves that every right prism over a convex polygon is Rupert: for every finite set
`V` of points of the plane whose convex hull has nonempty interior, and every half-height `h > 0`, the set
`conv(V) × [-h, h]` is Rupert. This contains all rectangular boxes, in particular the cube
(these are already covered by Theorem B of the paper). Other polyhedra are
not treated; in full generality the conjecture has since been refuted (Steininger and Yurkevich,
arXiv:2508.18475), so only positive results for classes can be expected. The paper proves the prism case for
bases it calls nontrivial double-arch polygons; we did not check whether the case of an arbitrary convex base
is in the literature.

Model: orientations are matrices in `SO(3)`, `shadow A x` is the first two coordinates of `A x`.

The parent stated only the conjugation rule for rotations of space.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2208_12912_c2

open Matrix

/-- The projection of `A x` to the first two coordinates. -/
def shadow (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![(A *ᵥ x) 0, (A *ᵥ x) 1]

/-- A set is Rupert if one of its shadows fits, after a translation, in the interior of another. -/
def IsRupert (Q : Set (Fin 3 → ℝ)) : Prop :=
  ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ B ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∃ t : Fin 2 → ℝ, ∀ x ∈ Q, shadow A x + t ∈ interior (shadow B '' Q)

/-- The right prism of height `2 h` over the convex hull of the finite planar set `V`. -/
def prism (V : Finset (Fin 2 → ℝ)) (h : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ![x 0, x 1] ∈ convexHull ℝ (V : Set (Fin 2 → ℝ)) ∧ |x 2| ≤ h}

theorem main : ∀ (V : Finset (Fin 2 → ℝ)) (h : ℝ), 0 < h →
    (interior (convexHull ℝ (V : Set (Fin 2 → ℝ)))).Nonempty → IsRupert (prism V h) := by sorry

end OMA.S_arxiv_2208_12912_c2
