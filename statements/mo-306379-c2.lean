-- corrects: mo-306379
import Mathlib

/-!
# Can we efficiently count modulo 2 the number of connected subgraphs of a planar graph?

Source: https://mathoverflow.net/questions/306379, asked by joro.

What the source asks. Let C be the number of connected spanning subgraphs of a graph G, that is,
the number of edge sets A ⊆ E such that the graph (V, A) is connected. The body of the question
makes clear that spanning subgraphs are meant: C is "the coefficient of z" in
F_G(z,2) = ∑_{A ⊆ E} z^{c(G_A)}, where c(G_A) is the number of components of (V, A). The asker
recalls T(G;x,y) = F_G(z,y)/H(G) for (x-1)(y-1) = z, deduces
F_G(z,2) ≡ C z ≡ T(G;z+1,2) H(G) (mod z²), sets z = 2 to get 2C ≡ 2 T(G;3,2) (mod 4), and
plans to compute C mod 2 from T(G;3,2), which is computable in polynomial time for planar G.
The title asks whether C mod 2 can be computed efficiently for planar G; the body asks "Will this
approach work?".

The earlier statement mo-306379 stated only the mod-4 identity for arbitrary multigraphs and was
rejected because it said nothing about planarity or about efficient computability.

How `main` matches the question. Graphs are finite multigraphs, loops and parallel edges allowed,
as usual for the Tutte polynomial: `ends e = (x, y)` says that edge `e` joins `x` and `y`. The
Tutte polynomial is evaluated at integers through its rank generating function, and F_G and H(G)
are the asker's polynomials, with the standard factor H(G) = (x-1)^{c(G)} (y-1)^{|V|}.
`main` is a conjunction of four parts.
(a1) F_G(z,2) = H(G) T(G;z+1,2) for every integer z: the asker's relation at y = 2, where
     z = (x-1)(y-1) = x - 1.
(a2) For G with at least one vertex, z² divides F_G(z,2) - C z for every integer z: the asker's
     "F_G(z,2) mod z² = C z" (no edge set has zero components).
(a3) If G is connected, then C ≡ T(G;3,2) (mod 2): the asker's conclusion at z = 2, where
     H(G) = 2. So the approach is correct: C mod 2 is read off from T(G;3,2). (If G is not
     connected, then C = 0 by (b).) The one ingredient of the approach that is not restated in
     Lean is the known theorem that T(G;3,2), a point of the hyperbola (x-1)(y-1) = 2 (the Ising
     model), is computable in polynomial time for planar G (F. Jaeger, D. L. Vertigan and
     D. J. A. Welsh, Math. Proc. Cambridge Philos. Soc. 108 (1990), 35-53); Mathlib has no model
     of polynomial-time computation that would let one state it.
(b)  For every finite multigraph, C is odd if and only if G is connected and has a proper
     2-colouring (is bipartite; a loop rules this out). This answers the title question: yes, and
     planarity is not needed. Connectivity and bipartiteness of a graph with n vertices and m edges
     are decided by one breadth-first search in O(n + m) steps, so C mod 2 is computable in linear
     time for every graph, planar or not. The efficiency claim is given in this form, by an
     explicit criterion made of two textbook linear-time graph properties, because Mathlib has no
     usable formal complexity model for graph algorithms. Since (b) holds for all graphs, it holds
     in particular for planar ones, which is why `main` has no planarity hypothesis (Mathlib also
     has no notion of planar graph).
Convention: the empty graph (no vertices) is excluded only from (a2), where the asker's remark
"the constant coefficient of F_G(z,2) is zero" fails for the silly reason that F_G(z,2) = 1.

Prior work: the MathOverflow question has no answers or comments. The identity between F_G and
the Tutte polynomial is the Fortuin-Kasteleyn relation (the notes cited by the asker,
https://iuuk.mff.cuni.cz/~andrew/Tutte.pdf, p. 9). Since C = T(G;1,2) ≡ T(G;1,0) (mod 2) for
connected G, (b) is equivalent to the folklore fact that the linear coefficient of the chromatic
polynomial is odd exactly for connected bipartite graphs; we found no published statement of (b)
itself.

Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_306379_c2

/-- The spanning subgraph G_A of the multigraph (V, E, ends) with edge set A ⊆ E: all of V as
vertex set, and x ~ y when x ≠ y and some edge of A joins x and y. It is recorded as a simple
graph (loops dropped, parallel edges merged), which changes neither connectivity nor the
number of connected components. -/
def spanningSubgraph {V E : Type} (ends : E → V × V) (A : Finset E) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => ∃ e ∈ A, ends e = (x, y)

/-- c(G_A), the number of connected components of the spanning subgraph G_A. -/
noncomputable def numComponents {V E : Type} (ends : E → V × V) (A : Finset E) : ℕ :=
  Nat.card (spanningSubgraph ends A).ConnectedComponent

/-- C, the number of connected spanning subgraphs: the number of edge sets A ⊆ E such that the
spanning subgraph G_A is connected. -/
noncomputable def numConnectedSpanning {V E : Type} (ends : E → V × V) : ℕ :=
  Nat.card {A : Finset E // (spanningSubgraph ends A).Connected}

/-- The rank r(A) = |V| - c(G_A) of an edge set A in the cycle matroid of the graph. -/
noncomputable def rank {V E : Type} [Fintype V] (ends : E → V × V) (A : Finset E) : ℕ :=
  Fintype.card V - numComponents ends A

/-- The Tutte polynomial evaluated at integers x, y, by its rank generating function
T(G;x,y) = ∑_{A ⊆ E} (x-1)^{r(E)-r(A)} (y-1)^{|A|-r(A)}. Both exponents are nonnegative
(r(A) ≤ r(E) and r(A) ≤ |A|), so the natural-number subtractions are exact. -/
noncomputable def tutte {V E : Type} [Fintype V] [Fintype E] (ends : E → V × V) (x y : ℤ) : ℤ :=
  ∑ A : Finset E, (x - 1) ^ (rank ends Finset.univ - rank ends A) * (y - 1) ^ (A.card - rank ends A)

/-- The asker's polynomial F_G(z,y) = ∑_{A ⊆ E} z^{c(G_A)} (y-1)^{|A|}, evaluated at integers. -/
noncomputable def polyF {V E : Type} [Fintype E] (ends : E → V × V) (z y : ℤ) : ℤ :=
  ∑ A : Finset E, z ^ numComponents ends A * (y - 1) ^ A.card

/-- The normalising factor H(G) = (x-1)^{c(G)} (y-1)^{|V|}, so that F_G(z,y) = H(G) T(G;x,y)
when z = (x-1)(y-1). -/
noncomputable def factorH {V E : Type} [Fintype V] [Fintype E] (ends : E → V × V) (x y : ℤ) : ℤ :=
  (x - 1) ^ numComponents ends Finset.univ * (y - 1) ^ Fintype.card V

/-- The multigraph is bipartite: it has a proper 2-colouring, a colouring of the vertices with
two colours in which the two ends of every edge get different colours. A graph with a loop has
none. -/
def IsBipartite {V E : Type} (ends : E → V × V) : Prop :=
  ∃ σ : V → Bool, ∀ e, σ (ends e).1 ≠ σ (ends e).2

/-- For every finite multigraph G = (V, E, ends), with C the number of connected spanning
subgraphs:
(a1) F_G(z,2) = H(G) T(G;z+1,2) for every integer z;
(a2) if G has a vertex, z² divides F_G(z,2) - C z for every integer z;
(a3) if G is connected, C ≡ T(G;3,2) (mod 2), so the asker's approach computes C mod 2 correctly;
(b) C is odd if and only if G is connected and bipartite. -/
theorem main : ∀ (V E : Type) [Fintype V] [Fintype E] (ends : E → V × V),
    (∀ z : ℤ, polyF ends z 2 = factorH ends (z + 1) 2 * tutte ends (z + 1) 2) ∧
    (Nonempty V → ∀ z : ℤ, z ^ 2 ∣ polyF ends z 2 - (numConnectedSpanning ends : ℤ) * z) ∧
    ((spanningSubgraph ends Finset.univ).Connected →
      (numConnectedSpanning ends : ℤ) % 2 = tutte ends 3 2 % 2) ∧
    (numConnectedSpanning ends % 2 = 1 ↔
      (spanningSubgraph ends Finset.univ).Connected ∧ IsBipartite ends) := by
  sorry

end OMA.S_mo_306379_c2
