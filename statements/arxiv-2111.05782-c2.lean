-- corrects: arxiv-2111.05782
import Mathlib

/-!
Uniqueness up to gauge of the edge signatures on plabic graphs that give totally non-negative Grassmannian points
https://arxiv.org/abs/2111.05782
Credit: @Harry-Jing

What the source asks. T. Lam attached to a plabic graph with positive edge weights a linear system for half-edge
vectors, depending on an edge signature in {0,1}, and left open the characterization of the admissible signatures:
those for which, for every choice of positive weights, the system has full rank and its solution at the boundary is a
point of the totally non-negative Grassmannian. S. Abenda and P. G. Grinevich (arXiv 2111.05782) answer this: they
construct an admissible signature, the geometric one, on every plabic graph (existence), and they prove that, when
each edge lies on a directed path from the boundary to the boundary (a PBDTP graph), every admissible signature is
equivalent to it under vertex gauge transformations (uniqueness; the completeness result of the Introduction and of
Section 6).

What this edition states. It is a PARTIAL answer: the uniqueness half. On a perfectly oriented PBDTP graph, as soon as
one signature is admissible, the admissible signatures are exactly the signatures gauge equivalent to it. The result is
due to Abenda and Grinevich. Here admissibility is stated with Lam's linear system itself, unique solvability for all
positive weights and non-negativity of all maximal minors of the boundary matrix.

What is NOT covered. The existence half (the explicit geometric signature built from winding and intersection numbers,
which needs the planar embedding, and its total signature on the faces), and the refinement in which total
non-negativity is assumed only for almost every weight.

What the earlier statement got wrong. It stated only the auxiliary parity criterion of Lemma 6.1, about two arbitrary
signatures, and mentioned neither Lam's system, nor the rank condition, nor total non-negativity.

Conventions. Boundary vertices are labelled by `Fin n` in their cyclic order (labels start at 0), internal vertices by
`V`, edges by `E` (parallel edges are allowed). A white vertex has exactly one incoming edge, a black vertex exactly
one outgoing edge. Planarity and the bound three on the valency are not needed for this half and are not assumed, so
every PBDTP plabic graph of the paper is covered. Full rank means, as in the paper, that the system has exactly one
solution once the canonical basis vectors are assigned to the boundary sinks.
-/

namespace OMA.S_arxiv_2111_05782_c2

/-- A finite directed bicoloured perfect graph with internal vertices `V`, edges `E` and `n` boundary vertices of
degree one. Each edge goes from `src e` to `tgt e`. A boundary vertex is a source (its edge is outgoing) or a sink (its
edge is incoming). A white internal vertex has exactly one incoming edge, a black one exactly one outgoing edge. -/
structure PerfectGraph (V E : Type) (n : ℕ) where
  /-- the starting vertex of an edge -/
  src : E → V ⊕ Fin n
  /-- the final vertex of an edge -/
  tgt : E → V ⊕ Fin n
  /-- the colour of an internal vertex: `true` is white, `false` is black -/
  white : V → Bool
  /-- every boundary vertex has degree one, and is a source or a sink -/
  boundary_degree_one : ∀ j : Fin n,
    ((∃! e, src e = Sum.inr j) ∧ ∀ e, tgt e ≠ Sum.inr j) ∨
      ((∃! e, tgt e = Sum.inr j) ∧ ∀ e, src e ≠ Sum.inr j)
  /-- a white vertex has exactly one incoming edge -/
  white_perfect : ∀ v, white v = true → ∃! e, tgt e = Sum.inl v
  /-- a black vertex has exactly one outgoing edge -/
  black_perfect : ∀ v, white v = false → ∃! e, src e = Sum.inl v

/-- There is a directed path (possibly of length zero) from the vertex `a` to the vertex `b`. -/
def PerfectGraph.Reaches {V E : Type} {n : ℕ} (G : PerfectGraph V E n) (a b : V ⊕ Fin n) : Prop :=
  Relation.ReflTransGen (fun u v => ∃ e, G.src e = u ∧ G.tgt e = v) a b

/-- The PBDTP condition: every edge lies on a directed path from the boundary to the boundary. -/
def PerfectGraph.IsPBDTP {V E : Type} {n : ℕ} (G : PerfectGraph V E n) : Prop :=
  ∀ e : E, ∃ i j : Fin n, G.Reaches (Sum.inr i) (G.src e) ∧ G.Reaches (G.tgt e) (Sum.inr j)

/-- Two vectors of `ℝ^n` for each edge `e = (U, V)`: the half-edge vector `z_{U,e}` at the starting vertex `U` and the
half-edge vector `z_{V,e}` at the final vertex `V`. -/
structure HalfEdgeVectors (E : Type) (n : ℕ) where
  /-- the half-edge vector at the starting vertex of the edge -/
  atStart : E → Fin n → ℝ
  /-- the half-edge vector at the final vertex of the edge -/
  atEnd : E → Fin n → ℝ

/-- Lam's system of relations for the weights `w` and the signature `ε`: for an edge `e = (U, V)` one has
`z_{U,e} = (-1)^(ε e) w_e z_{V,e}`; at a white vertex the half-edge vectors add up to zero; at a black vertex all the
half-edge vectors are equal. -/
def PerfectGraph.LamRelations {V E : Type} {n : ℕ} [DecidableEq V] [Fintype E] (G : PerfectGraph V E n)
    (w : E → ℝ) (ε : E → ZMod 2) (z : HalfEdgeVectors E n) : Prop :=
  (∀ e, z.atStart e = ((-1 : ℝ) ^ (ε e).val * w e) • z.atEnd e) ∧
  (∀ v, G.white v = true →
    (∑ e with G.src e = Sum.inl v, z.atStart e) + (∑ e with G.tgt e = Sum.inl v, z.atEnd e) = 0) ∧
  (∀ v, G.white v = false →
    (∀ e f, G.src e = Sum.inl v → G.src f = Sum.inl v → z.atStart e = z.atStart f) ∧
    (∀ e f, G.src e = Sum.inl v → G.tgt f = Sum.inl v → z.atStart e = z.atEnd f) ∧
    (∀ e f, G.tgt e = Sum.inl v → G.tgt f = Sum.inl v → z.atEnd e = z.atEnd f))

/-- The boundary condition: the half-edge vector at the boundary sink `b_j` is the canonical basis vector `E_j`. -/
def PerfectGraph.SinkCondition {V E : Type} {n : ℕ} (G : PerfectGraph V E n) (z : HalfEdgeVectors E n) : Prop :=
  ∀ e j, G.tgt e = Sum.inr j → z.atEnd e = Pi.single j 1

/-- The base `I` of the orientation: the set of labels of the boundary sources. -/
def PerfectGraph.sources {V E : Type} {n : ℕ} [DecidableEq V] [Fintype E] (G : PerfectGraph V E n) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ e, G.src e = Sum.inr i

/-- The boundary matrix of a system of half-edge vectors. If `i_1 < ... < i_k` are the boundary sources, its `r`-th row
is `E_{i_r} - z_{b_{i_r}}`, where `z_{b_i}` is the half-edge vector at the boundary source `b_i` (the sum below has one
term, because `b_i` has degree one). -/
def PerfectGraph.boundaryMatrix {V E : Type} {n : ℕ} [DecidableEq V] [Fintype E] (G : PerfectGraph V E n)
    (z : HalfEdgeVectors E n) : Matrix (Fin G.sources.card) (Fin n) ℝ :=
  fun r => Pi.single (G.sources.orderEmbOfFin rfl r) 1 -
    ∑ e with G.src e = Sum.inr (G.sources.orderEmbOfFin rfl r), z.atStart e

/-- The matrix `A` represents a point of the totally non-negative Grassmannian `Gr(k,n)`: it has rank `k` and all its
maximal minors, with columns in increasing order, are non-negative. -/
def IsTotallyNonnegative {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) : Prop :=
  A.rank = k ∧ ∀ c : Fin k ↪o Fin n, 0 ≤ (A.submatrix id c).det

/-- Lam's problem: the signature `ε` is admissible if, for every choice of positive weights, Lam's system with the
canonical basis vectors at the boundary sinks has exactly one solution, and the boundary matrix of the solution is a
point of the totally non-negative Grassmannian. -/
def PerfectGraph.IsAdmissible {V E : Type} {n : ℕ} [DecidableEq V] [Fintype E] (G : PerfectGraph V E n)
    (ε : E → ZMod 2) : Prop :=
  ∀ w : E → ℝ, (∀ e, 0 < w e) →
    (∃! z : HalfEdgeVectors E n, G.LamRelations w ε z ∧ G.SinkCondition z) ∧
    ∀ z : HalfEdgeVectors E n, G.LamRelations w ε z → G.SinkCondition z →
      IsTotallyNonnegative (G.boundaryMatrix z)

/-- Equivalence of signatures: they differ by a vertex gauge transformation `η`, defined on the internal vertices and
extended by zero to the boundary vertices. -/
def PerfectGraph.GaugeEquivalent {V E : Type} {n : ℕ} (G : PerfectGraph V E n) (ε₁ ε₂ : E → ZMod 2) : Prop :=
  ∃ η : V → ZMod 2, ∀ e,
    ε₂ e = ε₁ e + Sum.elim η (fun _ => 0) (G.src e) + Sum.elim η (fun _ => 0) (G.tgt e)

/-- Uniqueness of the admissible signature up to gauge (Abenda and Grinevich): on a perfectly oriented graph in which
every edge lies on a directed path from the boundary to the boundary, if `ε` is an admissible signature, then the
admissible signatures are exactly the signatures which are gauge equivalent to `ε`. -/
theorem main : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (n : ℕ)
    (G : PerfectGraph V E n), G.IsPBDTP →
    ∀ ε : E → ZMod 2, G.IsAdmissible ε →
      ∀ ε' : E → ZMod 2, G.IsAdmissible ε' ↔ G.GaugeEquivalent ε ε' := by sorry

end OMA.S_arxiv_2111_05782_c2
