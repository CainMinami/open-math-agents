-- corrects: arxiv-2604.04026
import Mathlib

/-!
# The least triangle density for continuous piecewise linear approximations of x y

Source: https://arxiv.org/abs/2604.04026 (version 1), Section 6, Conjecture 6.1: "Let T be any
locally finite triangulation of ℝ² and let f be a continuous pwl. ε-approximation of F(x, y) = xy
with respect to T. Then the triangle density satisfies" δ(T) ≥ √3 / (8 ε).

**What was wrong.** The statement was Theorem 5.13 of the source, a polynomial inequality on a box,
which is proved there. Triangulations did not appear.

**What changed.** Conjecture 6.1 is stated, with the density of Definition 2.5.

Notes.
* A triangulation of the plane is a simplicial complex of Mathlib that covers the plane, in which
  every face is a face of a triangle, and only finitely many triangles meet a bounded set. Two
  triangles meet in a common face or not at all, as in Definition 2.3 of the source.
* f is affine on each closed triangle. So it is continuous. The error is at most ε at every point.
* The density is the limsup, for ℓ → ∞, of the number of triangles that meet the square with the
  side ℓ and the centre 0, divided by ℓ². It is taken in the extended reals, since it may be
  infinite.
* The value √3 / (8 ε) is attained by a tiling with triangles of area 8 √3 ε / 3 (Theorem 1.3 of the
  source), so the bound cannot be larger. The source proves the bound for parallelogram tilings.
* Without continuity smaller densities are possible: the source finds single triangles of area 32 √3
  ε / 9 (Theorem 5.14).
-/

namespace OMA.S_arxiv_2604_04026_c2

open Filter

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The triangles of a complex: the faces with three vertices. -/
def triangles (K : Geometry.SimplicialComplex ℝ Plane) : Set (Finset Plane) :=
  {t | t ∈ K.faces ∧ t.card = 3}

/-- The square with centre 0 and side l. -/
def square (l : ℝ) : Set Plane := {x | |x 0| ≤ l / 2 ∧ |x 1| ≤ l / 2}

/-- The triangles that meet the square with side l. -/
def meeting (K : Geometry.SimplicialComplex ℝ Plane) (l : ℝ) : Set (Finset Plane) :=
  {t | t ∈ triangles K ∧ (convexHull ℝ (t : Set Plane) ∩ square l).Nonempty}

/-- Locally finite triangulations of the plane. -/
def IsTriangulation (K : Geometry.SimplicialComplex ℝ Plane) : Prop :=
  K.space = Set.univ ∧ (∀ s ∈ K.faces, ∃ t ∈ triangles K, s ⊆ t) ∧
    ∀ l : ℝ, (meeting K l).Finite

/-- f is affine on every triangle and differs from x y by at most ε. -/
def IsApproximation (K : Geometry.SimplicialComplex ℝ Plane) (ε : ℝ) (f : Plane → ℝ) : Prop :=
  (∀ t ∈ triangles K, ∃ A : Plane →ᵃ[ℝ] ℝ, ∀ x ∈ convexHull ℝ (t : Set Plane), f x = A x) ∧
    ∀ x : Plane, |f x - x 0 * x 1| ≤ ε

/-- The triangle density (Definition 2.5 of the source). -/
noncomputable def density (K : Geometry.SimplicialComplex ℝ Plane) : EReal :=
  limsup (fun l : ℝ => (((meeting K l).ncard : ℝ) / l ^ 2).toEReal) atTop

/-- The density is at least √3 / (8 ε). -/
theorem main : ∀ (K : Geometry.SimplicialComplex ℝ Plane) (ε : ℝ) (f : Plane → ℝ), 0 < ε →
    IsTriangulation K → IsApproximation K ε f →
    (Real.sqrt 3 / (8 * ε)).toEReal ≤ density K := by
  sorry

end OMA.S_arxiv_2604_04026_c2
