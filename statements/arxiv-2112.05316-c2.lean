-- corrects: arxiv-2112.05316
import Mathlib

/-!
# The DP color function of edge-gluings of graphs

Source: https://arxiv.org/abs/2112.05316
Credit: @pankajarm; the mathematics is due to Hemanshu Kaul, Michael Maxfield, Jeffrey A. Mudrock
and Seth Thomason (Theorem 4 of the source).

Becker et al. asked (Question 2 of the source): if `G` is a `K_p`-gluing of graphs
`G_1, ..., G_n`, is `P_DP(G, m) ≤ ∏ P_DP(G_i, m) / (m (m - 1) ⋯ (m - p + 1))^(n - 1)` whenever
`m ≥ p`? Here `P_DP(G, m)` is the DP color function: the minimum, over all `m`-fold covers of `G`,
of the number of DP-colorings. Becker et al. proved it for `p = 1`. Theorem 4 of the source proves it
for edge-gluings, `p = 2`. The source also shows that the answer is no for triangle-gluings, `p = 3`.
It proves a relaxed form for all `p` (with `P_DP(G_i, m)` replaced by the minimum over covers that
are full and canonically labelled on the clique). It leaves Questions 2 and 3 open for `p ≥ 4`, and
it poses Conjecture 6 (for a clique `K` with `|K| ≥ 3` and all large `m`, some optimal cover is
conducive to `K`), which stays open.

This edition states Theorem 4 for two graphs (`n = 2`), the case that answers the question of
Becker et al. for `p = 2`. The case of `n` graphs follows from it by induction on `n`: glue one graph
at a time. Neither the case `p ≥ 4` of the question nor Conjecture 6 is stated here.

Theorem. Let `G` be a finite graph and let `A`, `B` be vertex sets with `A ∪ B = V(G)` and
`A ∩ B = {u, v}`, where `uv` is an edge of `G`. Suppose every edge of `G` lies inside `A` or inside
`B`. Then `G` is the edge-gluing of `G_1 = G[A]` and `G_2 = G[B]` along `uv`, and every edge-gluing
arises this way up to isomorphism. (The last hypothesis makes `G` exactly the gluing. The inequality
also holds without it, since adding edges to a graph cannot increase its DP color function.)
The theorem says that for every `m ≥ 2`, `P_DP(G, m) · m (m - 1) ≤ P_DP(G_1, m) · P_DP(G_2, m)`.
This is the inequality of the question with the division cleared.

Conventions. As in the source, the fibre `L(x)` of a vertex `x` is `{x} × {0, ..., m-1}`. An
`m`-fold cover of `G` is a graph `H` on `V(G) × Fin m` whose edges between two fibres `L(x)`, `L(y)`
exist only when `xy` is an edge of `G` and form a matching (possibly empty, not necessarily perfect).
The source also makes each fibre a clique. Those edges are left out here. This changes nothing,
because a DP-coloring picks exactly one vertex from each fibre. A DP-coloring (an `H`-coloring) is an
independent set of `H` with one vertex in each fibre, written here as a map `c` with `(x, c x)` the
chosen vertex. `numColorings H` is the number of them, and `dpColorFn G m` is its minimum over all
`m`-fold covers of `G`.

The former edition fixed one small graph family and four colors. Its `main` said only that some
stage of one particular triangle-gluing sequence has a larger DP color count than the previous
stage. It stated neither the question of Becker et al. nor any general gluing inequality, and it did
not define DP covers of arbitrary graphs.
-/

namespace OMA.S_arxiv_2112_05316_c2

variable {V : Type}

/-- `H` is an `m`-fold cover of `G`: the fibre of `x` is `{x} × Fin m`; every edge of `H` joins
fibres of adjacent vertices of `G`; and between two fibres the edges form a matching (each vertex of
`L(x)` has at most one neighbour in `L(y)`). -/
def IsCover (G : SimpleGraph V) (m : ℕ) (H : SimpleGraph (V × Fin m)) : Prop :=
  (∀ x y : V, ∀ i j : Fin m, H.Adj (x, i) (y, j) → G.Adj x y) ∧
  (∀ x y : V, ∀ i j k : Fin m, H.Adj (x, i) (y, j) → H.Adj (x, i) (y, k) → j = k)

/-- A DP-coloring (`H`-coloring): one vertex `(x, c x)` of each fibre, no two of them adjacent in
`H`. -/
def IsDPColoring {m : ℕ} (H : SimpleGraph (V × Fin m)) (c : V → Fin m) : Prop :=
  ∀ x y : V, ¬ H.Adj (x, c x) (y, c y)

/-- The number of DP-colorings of the cover `H`. -/
noncomputable def numColorings {m : ℕ} (H : SimpleGraph (V × Fin m)) : ℕ :=
  Nat.card {c : V → Fin m // IsDPColoring H c}

/-- The DP color function `P_DP(G, m)`: the least number of DP-colorings of an `m`-fold cover of
`G`. -/
noncomputable def dpColorFn (G : SimpleGraph V) (m : ℕ) : ℕ :=
  sInf (numColorings '' {H : SimpleGraph (V × Fin m) | IsCover G m H})

theorem main : ∀ (V : Type) [Finite V] (G : SimpleGraph V) (A B : Set V) (u v : V),
    G.Adj u v → A ∩ B = {u, v} → A ∪ B = Set.univ →
    (∀ x y : V, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) →
    ∀ m : ℕ, 2 ≤ m →
      dpColorFn G m * (m * (m - 1)) ≤ dpColorFn (G.induce A) m * dpColorFn (G.induce B) m := by
  sorry

end OMA.S_arxiv_2112_05316_c2
