-- corrects: arxiv-1905.00721
import Mathlib

/-!
# Conjecture 1 on harmonic degrees of convex mosaics

Source: Gábor Domokos and Zsolt Lángi, *On some average properties of convex
mosaics*, §1.1 and Conjecture 1, https://arxiv.org/abs/1905.00721.

The previous statement gave numerical results about iterated foams, the
barycentric subdivision of the cubic mosaic, and a general elementary bound.
This statement instead asserts the conjectured strict lower bound and weak
upper bound for all normal, convex, face-to-face mosaics in dimensions at
least three, as in the catalogue problem. The paper treats dimensions one
and two separately, with harmonic degrees one and two respectively.

Cells are finite convex hulls. A common face is a convex extreme subset of
each cell, with the empty intersection allowed. Normality is expressed using
coordinate boxes (balls for the sup norm). Uniform inner and outer box radii
are equivalent to uniform Euclidean ball radii in each fixed dimension.
The degree averages use growing Euclidean balls, with a cell sampled when
the whole cell lies in the ball. As in §1.1, both limits are assumed to exist.
-/

namespace OMA.S_arxiv_1905_00721_c2

open Set Filter Topology

abbrev Space (d : ℕ) := Fin d → ℝ

structure Mosaic (d : ℕ) where
  cells : Set (Set (Space d))
  polytope : ∀ C ∈ cells, ∃ V : Finset (Space d), C = convexHull ℝ (V : Set (Space d))
  cover : ∀ x : Space d, ∃ C ∈ cells, x ∈ C
  interior_disjoint : cells.PairwiseDisjoint interior
  face_to_face : ∀ C ∈ cells, ∀ D ∈ cells,
    IsExtreme ℝ C (C ∩ D) ∧ IsExtreme ℝ D (C ∩ D)
  normal : ∃ r R : ℝ, 0 < r ∧ r < R ∧ ∀ C ∈ cells,
    ∃ a b : Space d, Metric.ball a r ⊆ C ∧ C ⊆ Metric.closedBall b R
  locally_finite : ∀ R : ℝ,
    {C ∈ cells | (C ∩ Metric.closedBall (0 : Space d) R).Nonempty}.Finite

noncomputable def euclideanBall (d : ℕ) (R : ℝ) : Set (Space d) :=
  {x | ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ≤ R}

def Mosaic.nodes {d : ℕ} (M : Mosaic d) : Set (Space d) :=
  {x | ∃ C ∈ M.cells, x ∈ C.extremePoints ℝ}

noncomputable def sampleMean {α : Type*} (S : Set α) (f : α → ℕ) : ℝ := by
  classical
  exact if h : S.Finite then
    (∑ a ∈ h.toFinset, (f a : ℝ)) / (h.toFinset.card : ℝ)
    else 0

noncomputable def Mosaic.cellMean {d : ℕ} (M : Mosaic d) (R : ℝ) : ℝ :=
  sampleMean {C ∈ M.cells | C ⊆ euclideanBall d R} (fun C => (C.extremePoints ℝ).ncard)

noncomputable def Mosaic.nodeMean {d : ℕ} (M : Mosaic d) (R : ℝ) : ℝ :=
  sampleMean (M.nodes ∩ euclideanBall d R)
    (fun x => {C ∈ M.cells | x ∈ C.extremePoints ℝ}.ncard)

theorem main : ∀ (d : ℕ), 3 ≤ d → ∀ (M : Mosaic d) (n v : ℝ),
    Tendsto M.nodeMean atTop (𝓝 n) → Tendsto M.cellMean atTop (𝓝 v) →
    (d : ℝ) < n * v / (n + v) ∧ n * v / (n + v) ≤ (2 : ℝ) ^ (d - 1) := by
  sorry

end OMA.S_arxiv_1905_00721_c2
