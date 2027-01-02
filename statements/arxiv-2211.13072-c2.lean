-- corrects: arxiv-2211.13072
import Mathlib

/-!
Graphs with purely imaginary per-spectrum: the Yan-Zhang partial solution of the Borowiecki-Jozwiak problem,
https://arxiv.org/abs/2211.13072
Credit: @Harry-Jing

The source (R. Singh and H. Wankhede, A note on graphs with purely imaginary per-spectrum) recalls Problem 1.1 of
Borowiecki and Jozwiak (1983): characterize those graphs which have purely imaginary per-spectrum, that is, those
graphs G for which every complex root of the permanental polynomial per(x I - A(G)) is purely imaginary (zero counts
as purely imaginary). The source says that the problem is still open and calls the theorem of Yan and Zhang (2004)
the most general partial solution.

This edition is a PARTIAL ANSWER, not a characterization. For every finite simple graph G it states
(1) the necessary condition (Proposition 2.3 of the source): if G has purely imaginary per-spectrum, then G is
    bipartite;
(2) the sufficient condition (W. Yan and F. Zhang, On the permanental polynomials of some graphs, J. Math. Chem. 35
    (2004), 175-188, as quoted in the abstract and in Section 1 of the source): if G is bipartite and contains no
    subgraph which is an even subdivision of K_{2,3}, then G has an orientation whose skew-adjacency matrix S
    satisfies per(x I - A(G)) = det(x I - S), and G has purely imaginary per-spectrum.

NOT covered: which bipartite graphs that do contain an even subdivision of K_{2,3} have purely imaginary per-spectrum
(Problem 1.2 of the source, open in general; K_{2,3} itself has not, some larger graphs have), and the converse of
Zhang and Li (2012) for the existence of the orientation.

What the earlier statement got wrong: it replaced the structural question by a generic root-location test (positive
semidefiniteness of a Hankel form of Newton sums), which is valid for any polynomial and says nothing about graphs.

Conventions. An even subdivision of K_{2,3} is obtained from K_{2,3} by repeatedly replacing an edge by a path of
length three; as the source notes, it is the same as a theta graph with all three parameters odd: two distinct
vertices joined by three internally disjoint paths, each of even length. This is how it is encoded here. The vertex
set is an arbitrary finite type (the empty graph is allowed; its permanental polynomial is 1).
-/

namespace OMA.S_arxiv_2211_13072_c2

/-- The permanental polynomial `per (x I - A(G))` of a finite simple graph, with complex coefficients.
`Matrix.charmatrix A` is Mathlib's name for the polynomial matrix `x I - A`. -/
noncomputable def permanentalPolynomial {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Polynomial ℂ :=
  (Matrix.charmatrix (G.adjMatrix ℂ)).permanent

/-- `G` has purely imaginary per-spectrum: every complex root of its permanental polynomial has real part zero. -/
def HasPurelyImaginaryPerSpectrum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∀ z : ℂ, (permanentalPolynomial G).IsRoot z → z.re = 0

/-- `G` has a subgraph which is an even subdivision of `K_{2,3}`: two distinct vertices `u`, `v` of `G` are joined by
three paths of `G`, each of even length, any two of which have only the end points `u` and `v` in common. -/
def ContainsEvenSubdivisionK23 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (u v : V) (p q r : G.Walk u v), u ≠ v ∧
    p.IsPath ∧ q.IsPath ∧ r.IsPath ∧
    Even p.length ∧ Even q.length ∧ Even r.length ∧
    (∀ w, w ∈ p.support → w ∈ q.support → w = u ∨ w = v) ∧
    (∀ w, w ∈ q.support → w ∈ r.support → w = u ∨ w = v) ∧
    (∀ w, w ∈ p.support → w ∈ r.support → w = u ∨ w = v)

/-- `S` is the skew-adjacency matrix of an orientation of `G`: for each edge `ij` of `G` exactly one of the two
entries `S i j`, `S j i` is `1` and the other one is `-1`; all other entries are `0`. -/
def IsSkewAdjacencyMatrix {V : Type*} (G : SimpleGraph V) (S : Matrix V V ℂ) : Prop :=
  (∀ i j, G.Adj i j → (S i j = 1 ∧ S j i = -1) ∨ (S i j = -1 ∧ S j i = 1)) ∧
    ∀ i j, ¬ G.Adj i j → S i j = 0

theorem main : ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (HasPurelyImaginaryPerSpectrum G → G.IsBipartite) ∧
    (G.IsBipartite → ¬ ContainsEvenSubdivisionK23 G →
      (∃ S : Matrix V V ℂ, IsSkewAdjacencyMatrix G S ∧ permanentalPolynomial G = S.charpoly) ∧
      HasPurelyImaginaryPerSpectrum G) := by sorry

end OMA.S_arxiv_2211_13072_c2
