-- corrects: mse-4655227
import Mathlib

/-!
Marjorie Senechal (2011): The question of packing tetrahedra is still unsolved. Is it still unsolved?
https://math.stackexchange.com/questions/4655227
Credit: @Harry-Jing

What the source asks: how densely can congruent regular tetrahedra be packed in space (the tetrahedron part of
Hilbert's 18th problem), and is that question still unsolved? The question quotes, as the best result it could find,
the packing of Chen, Engel and Glotzer, described there as the densest known packing of regular tetrahedra (85.63%).

What this edition states: a PARTIAL answer, namely that best known lower bound, with its exact value. There is a
packing of space by regular tetrahedra of edge length 1 whose density exists and equals 4000/4671 = 0.856347...
This is Theorem 1 of E. R. Chen, M. Engel, S. C. Glotzer, Dense crystalline dimer packings of regular tetrahedra,
Discrete Comput. Geom. 44 (2010), https://arxiv.org/abs/1001.0586 (the result is theirs). Consequently the maximal
packing density of regular tetrahedra is at least 4000/4671.

What is NOT covered: whether 4000/4671 is the maximal density. That is open, as far as is known (the thread has no
answer, and the published upper bounds are only very slightly below 1), and nothing here claims that it is optimal.

What the earlier statement got wrong: it only said that no whole number of dihedral angles arccos(1/3) makes a full
turn, which is a textbook remark about one edge and says nothing about packings or their density.

Conventions: space is EuclideanSpace R (Fin 3); tetrahedra are solid (closed convex hulls), arbitrary rotations and
reflections are allowed, and two different members of a packing may touch but have disjoint interiors; the density is
the limit, as the radius tends to infinity, of the covered fraction of the ball with a given centre, and it is
required to be the same for every centre. Edge length 1 is a normalisation, since density is invariant under scaling.
-/

namespace OMA.S_mse_4655227_c2

open MeasureTheory

/-- `t` is a solid regular tetrahedron of edge length `1` in Euclidean 3-space: the convex hull of four points whose
mutual distances are all equal to `1`. -/
def IsUnitRegularTetrahedron (t : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3),
    (∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) ∧ t = convexHull ℝ (Set.range v)

/-- `P` is a packing of regular tetrahedra: every member of the collection `P` is a solid regular tetrahedron of edge
length `1`, and any two different members have disjoint interiors. -/
def IsTetrahedronPacking (P : Set (Set (EuclideanSpace ℝ (Fin 3)))) : Prop :=
  (∀ t ∈ P, IsUnitRegularTetrahedron t) ∧
    ∀ t ∈ P, ∀ u ∈ P, t ≠ u → Disjoint (interior t) (interior u)

/-- The collection `P` of subsets of space has (asymptotic) density `δ`: for every centre `x`, the fraction of the
ball of radius `R` around `x` that is covered by the members of `P` tends to `δ` as `R` tends to infinity. -/
def HasDensity (P : Set (Set (EuclideanSpace ℝ (Fin 3)))) (δ : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin 3),
    Filter.Tendsto
      (fun R : ℝ => volume.real (⋃₀ P ∩ Metric.ball x R) / volume.real (Metric.ball x R))
      Filter.atTop (nhds δ)

/-- There is a packing of regular tetrahedra of density `4000/4671` (Chen, Engel and Glotzer, 2010). -/
theorem main :
    ∃ P : Set (Set (EuclideanSpace ℝ (Fin 3))),
      IsTetrahedronPacking P ∧ HasDensity P (4000 / 4671) := by sorry

end OMA.S_mse_4655227_c2
