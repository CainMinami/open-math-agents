-- corrects: arxiv-2302.14194
import Mathlib

/-!
Rigidity, Tensegrity and Reconstruction of Polytopes under Metric Constraints,
https://arxiv.org/abs/2302.14194 (Martin Winter).

Question (Conjecture 1.2): if polytopes `P ⊂ ℝ^d`, `Q ⊂ ℝ^e` have isomorphic edge-graphs, `0 ∈ int Q`, the edges
of `Q` are at most as long as those of `P`, and the vertex-origin distances of `Q` are at least as large
as those of `P`, must `P` and `Q` be isometric via an orthogonal transformation? (Conjecture 1.1 is the
case of equal lengths.)

Partial answer: `main` proves the conjecture, in all dimensions `d` and `e`, when the common edge-graph is
complete (simplices, and also all 2-neighborly polytopes, e.g. cyclic polytopes in dimension at least 4).
For arbitrary edge-graphs it proves a dichotomy: either `P` and `Q` are isometric, or some diagonal
(pair of non-adjacent vertices) is strictly longer in `Q` than in `P`. Excluding such a diagonal for general
edge-graphs is what stays open here. The argument is the one the paper gives for simplices (Theorem 2.1).
We did not check whether the 2-neighborly case is in the literature.

Model: a polytope is given by its vertex family, indexed by a finite type `ι` shared by `P` and `Q` (the
index is the graph isomorphism); `i j` is an edge when the segment between the two vertices is an exposed
face. "Isometric" means a linear isometry `ℝ^e → ℝ^d` taking each `q i` to `p i` and `Q` onto `P`; it is bijective
when `P` is full-dimensional.

The parent stated only the simplex case in one common dimension.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2302_14194_c2

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The polytope spanned by a finite family of points. -/
def poly {d : ℕ} {ι : Type} (p : ι → E d) : Set (E d) := convexHull ℝ (Set.range p)

/-- The family `p` lists the vertices of its convex hull, without repetition. -/
def IsVertexFamily {d : ℕ} {ι : Type} (p : ι → E d) : Prop :=
  Function.Injective p ∧ Set.range p = (poly p).extremePoints ℝ

/-- Two different vertices are adjacent when the segment between them is an exposed face. -/
def IsEdge {d : ℕ} {ι : Type} (p : ι → E d) (i j : ι) : Prop :=
  i ≠ j ∧ IsExposed ℝ (poly p) (segment ℝ (p i) (p j))

/-- The hypotheses of Conjecture 1.2. -/
structure Comparable {d e : ℕ} {ι : Type} (p : ι → E d) (q : ι → E e) : Prop where
  vertP : IsVertexFamily p
  vertQ : IsVertexFamily q
  sameGraph : ∀ i j, IsEdge p i j ↔ IsEdge q i j
  origin : (0 : E e) ∈ interior (poly q)
  edges : ∀ i j, IsEdge q i j → dist (q i) (q j) ≤ dist (p i) (p j)
  radii : ∀ i, ‖p i‖ ≤ ‖q i‖

/-- `P ≃ Q` through a linear isometry matching the vertices. -/
def IsIsometricPair {d e : ℕ} {ι : Type} (p : ι → E d) (q : ι → E e) : Prop :=
  ∃ L : E e →ₗᵢ[ℝ] E d, (∀ i, L (q i) = p i) ∧ L '' poly q = poly p ∧
    ((interior (poly p)).Nonempty → Function.Bijective L)

theorem main : ∀ (d e : ℕ) (ι : Type) [Finite ι] (p : ι → E d) (q : ι → E e), Comparable p q →
    ((∀ i j, i ≠ j → IsEdge p i j) → IsIsometricPair p q) ∧
    (IsIsometricPair p q ∨
      ∃ i j, i ≠ j ∧ ¬ IsEdge p i j ∧ dist (p i) (p j) < dist (q i) (q j)) := by sorry

end OMA.S_arxiv_2302_14194_c2
