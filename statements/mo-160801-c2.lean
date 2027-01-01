-- corrects: mo-160801
import Mathlib

/-!
# Does high min degree and high odd girth imply near bipartiteness?
Source: https://mathoverflow.net/questions/160801, asked by rishig.

The Andrásfai–Erdős–Sós theorem says that an `n`-vertex graph with odd girth at least `k`
(no odd cycle shorter than `k`) and minimum degree more than `2n/k` is bipartite. The asker asks
whether this degrades gracefully: if the minimum degree is only `n/(100k)`, can one remove some
number of vertices or edges to get a bipartite graph? Louis Esperet answered with a blow-up of the
cycle `C_k` that needs about `n/k` vertex deletions, and the asker replied that he would love a
proof that `O(n/k)` deletions are enough.

The earlier statement mo-160801 asked for `o(n)` deletions at each fixed `k ≥ 3`, a reading that
complete graphs refute at `k = 3`; it did not state the `O(n/k)` form the asker asked for.

`main` is a conjunction.
(1) Graceful degradation, for every constant `c > 0` in place of the question's `1/100`: there is
a constant `C` such that every finite simple graph on `n` vertices with odd girth at least `k` and
minimum degree at least `c·n/k` becomes bipartite after deleting at most `C·n/k` vertices, and also
after deleting at most `C·(n/k)²` edges. `C` depends only on `c`, not on `n`, `k` or the graph.
(2) These orders cannot be improved, even at degree `2n/k`: for odd `k ≥ 3` and `t ≥ 1` there is a
`2t`-regular graph on `n = k·t` vertices with odd girth at least `k` in which every vertex set whose
deletion leaves a bipartite graph has at least `t = n/k` elements and every such edge set at least
`t² = (n/k)²` elements (the blow-up of `C_k`, the deterministic form of Esperet's example).
Conventions: odd girth is stated literally with Mathlib cycles (`Walk.IsCycle`), vacuous for a
graph with no odd cycle; "bipartite" is Mathlib's `IsBipartite` (2-colourable); deleting the vertex
set `R` is the induced subgraph on the complement of `R`; deleting the edge set `D` is
`deleteEdges`. Every `k ≥ 1` is allowed: for small `k` the bound `C·n/k` is weak but true, and the
content is that `C` is uniform in `k` and `n`.

Prior work: Louis Esperet's answer on the page (lower-bound example, part (2)); Ben Barber's
comment on the page (the Andrásfai–Erdős–Sós statement for odd girth at least `k`).
J. Komlós, "Covering odd cycles", Combinatorica 17 (1997) 393–400,
https://doi.org/10.1007/BF01215920, proves with no degree condition that every `n`-vertex graph
with odd girth at least `k` becomes bipartite after deleting `O(n²/k²)` edges, and that this
order is best possible (in the form "a graph `ε`-far from bipartite has an odd cycle of length
`O(ε^(-1/2))`, which is best possible", quoted in the remark after Lemma 2.4 of
https://arxiv.org/abs/2301.07693); Komlós also gives the order `Θ((n/k) log(n/k))` for the
number of vertex deletions with no degree condition. So the edge half of (1) is a weaker form of
Komlós's theorem (it adds a degree hypothesis), and the order `(n/k)²` of the edge lower bound in
(2) is his. Earlier, E. Győri, A. V. Kostochka, T. Łuczak, "Graphs without short odd cycles are
nearly bipartite", Discrete Math. 163 (1997) 279–284, https://doi.org/10.1016/0012-365X(95)00321-5,
proved at odd girth `εn` the vertex bound `O((1/ε) log(1/ε))`, best possible up to a constant
factor, and an edge bound with a squared logarithm; S. Har-Peled, S. Rahul,
https://arxiv.org/abs/1810.01832, reprove the vertex bound `O((n/k) log(n/k))`. Without a degree
condition the logarithm in the vertex bound cannot be dropped. No published form of the
minimum-degree vertex bound of (1), `O(n/k)` vertex deletions at minimum degree `c·n/k`, was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_160801_c2

/-- `G` has odd girth at least `k`: every cycle of odd length in `G` has length at least `k`
(vacuous when `G` has no odd cycle). -/
def OddGirthAtLeast {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → Odd c.length → k ≤ c.length

/-- (1) For every `c > 0` there is `C` such that every finite simple graph `G` on `n` vertices with
odd girth at least `k` and minimum degree at least `c·n/k` becomes bipartite after deleting some
set of at most `C·n/k` vertices, and also after deleting some set of at most `C·(n/k)²` edges.
(2) For odd `k ≥ 3` and `t ≥ 1` there is a `2t`-regular graph on `k·t` vertices with odd girth at
least `k` such that deleting fewer than `t` vertices, or fewer than `t²` edges, never leaves a
bipartite graph. -/
theorem main :
    (∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (k : ℕ), 0 < k → OddGirthAtLeast G k →
        (∀ v : V, c * (Fintype.card V : ℝ) / k ≤ G.degree v) →
        (∃ R : Finset V, (R.card : ℝ) ≤ C * (Fintype.card V : ℝ) / k ∧
            (G.induce ((↑R : Set V)ᶜ)).IsBipartite) ∧
        (∃ D : Finset (Sym2 V), (D.card : ℝ) ≤ C * ((Fintype.card V : ℝ) / k) ^ 2 ∧
            (G.deleteEdges (↑D : Set (Sym2 V))).IsBipartite)) ∧
    (∀ k t : ℕ, 3 ≤ k → Odd k → 1 ≤ t →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = k * t ∧ OddGirthAtLeast G k ∧ (∀ v : V, G.degree v = 2 * t) ∧
        (∀ R : Finset V, (G.induce ((↑R : Set V)ᶜ)).IsBipartite → t ≤ R.card) ∧
        (∀ D : Finset (Sym2 V), (G.deleteEdges (↑D : Set (Sym2 V))).IsBipartite →
          t ^ 2 ≤ D.card)) := by
  sorry

end OMA.S_mo_160801_c2
