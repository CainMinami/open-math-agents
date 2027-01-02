-- corrects: arxiv-2605.24933
import Mathlib

/-!
# AT-free graphs: the path covering number is the scattering number

Source: https://arxiv.org/abs/2605.24933 (version 2), Conjecture 1.4: "For any AT-free graph G, J_G
is of König type.", with Theorem 1.1: "Let G be a graph. Then J_G is of König type if and only if
π(G) = sc∗(G)."

**What was wrong.** The statement was Proposition 4.3 of the source, an easy identity between the
largest linear forest and the path covering number. The conjecture was not stated.

**What changed.** The conjecture is stated in the graph-theoretic form that Theorem 1.1 of the
source gives: for every AT-free graph, π(G) = sc∗(G).

Notes.
* J_G is the binomial edge ideal of G. Its König type is not defined here: the equivalence of
  Theorem 1.1 is used in its place.
* π(G) is the least number of vertex-disjoint paths that cover the vertices (Definition 4.1); a
  single vertex is a path.
* sc∗(G) is the largest value of c(S) − |S| over all sets S of vertices, where c(S) is the number of
  connected components of G without S (Definition 4.5).
* Definition 7.1: three pairwise non-adjacent vertices form an asteroidal triple if each two of them
  are joined by a path that avoids the neighbourhood of the third. AT-free means that there is none.
* The inequality sc∗(G) ≤ π(G) holds for every graph (Proposition 4.8). The equality is known for
  cocomparability graphs, and the source checked it for all AT-free graphs with at most 9 vertices.
-/

namespace OMA.S_arxiv_2605_24933_c2

/-- G has no asteroidal triple, that is, no three pairwise non-adjacent vertices of which each two
are joined by a walk that avoids the neighbours of the third. -/
def ATFree {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c ∧
    (∃ p : G.Walk a b, ∀ w ∈ p.support, ¬ G.Adj c w) ∧
    (∃ p : G.Walk b c, ∀ w ∈ p.support, ¬ G.Adj a w) ∧
    (∃ p : G.Walk a c, ∀ w ∈ p.support, ¬ G.Adj b w)

/-- The vertices of G are covered by q disjoint paths, given as lists of vertices. -/
def HasPathCover {V : Type} (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ P : Fin q → List V,
    (∀ i, P i ≠ [] ∧ (P i).Nodup ∧ List.IsChain G.Adj (P i)) ∧ ∀ v, ∃! i, v ∈ P i

/-- The number of connected components of G without the vertices of S. -/
noncomputable def componentsWithout {V : Type} (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card (G.induce {v : V | v ∉ S}).ConnectedComponent

/-- **Conjecture 1.4, in the form of Theorem 1.1.** For every finite AT-free graph, the least
number of disjoint paths that cover the vertices is the largest value of c(S) − |S|. -/
theorem main : ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), ATFree G →
    ∃ q : ℕ, IsLeast {m : ℕ | HasPathCover G m} q ∧
      IsGreatest {m : ℤ | ∃ S : Finset V, m = (componentsWithout G S : ℤ) - (S.card : ℤ)}
        (q : ℤ) := by
  sorry

end OMA.S_arxiv_2605_24933_c2
