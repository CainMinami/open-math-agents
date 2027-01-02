-- corrects: arxiv-2112.05316-c2
import Mathlib

/-!
# Conjecture on K-canonical DP-colorings and the DP color function

Source: https://arxiv.org/abs/2112.05316
("The DP Color Function of Clique-Gluings of Graphs", Conjecture 6.)

The previous edition `arxiv-2112.05316-c2` formalized only Theorem 4 of the source (the edge-gluing
inequality for two graphs, `p = 2`), which is already proved in the paper, and omitted the paper's
main open conjecture on extremal covers (Conjecture 6). The core cover and DP-coloring definitions
(`IsCover`, `IsDPColoring`, `numColorings`, `dpColorFn`) below are reused from `arxiv-2112.05316-c2`.

Given a nonempty, finite, simple, connected graph `G` and a clique `K` in `G`, an `m`-fold cover
`H` of `G` is called *full* if the matching between the fibres `L(x)` and `L(y)` is perfect for
every edge `xy` of `G`. It is called *conducive* to `K` if it is full and the induced subcover on
`K` admits a canonical labeling, meaning each fibre `L(u)` (`u ∈ K`) can be permuted so that for
every edge `uv` inside `K`, the matching pairs identically indexed vertices. The `K`-canonical DP
color function `P'_DP(G, K, m)` is the minimum of `P_DP(G, H)` over all `m`-fold covers `H` of `G`
that are conducive to `K`.

Conjecture 6 of the source asks whether for every finite connected simple graph `G` and every
clique `K` of `G` with `|K| ≥ 3`, there exists a positive integer `N` such that
`P'_DP(G, K, m) = P_DP(G, m)` for all `m ≥ N`.
-/

namespace OMA.S_arxiv_2112_05316_c3

variable {V : Type}

/-- `H` is an `m`-fold cover of `G`: the fibre of `x` is `{x} × Fin m`; every edge of `H` joins
fibres of adjacent vertices of `G`; and between two fibres the edges form a matching (each vertex of
`L(x)` has at most one neighbour in `L(y)`). -/
def IsCover (G : SimpleGraph V) (m : ℕ) (H : SimpleGraph (V × Fin m)) : Prop :=
  (∀ x y : V, ∀ i j : Fin m, H.Adj (x, i) (y, j) → G.Adj x y) ∧
  (∀ x y : V, ∀ i j k : Fin m, H.Adj (x, i) (y, j) → H.Adj (x, i) (y, k) → j = k)

/-- `H` is a full `m`-fold cover of `G`: it is an `m`-fold cover and for every edge `xy` of `G`,
the matching between the fibres of `x` and `y` is perfect. -/
def IsFullCover (G : SimpleGraph V) (m : ℕ) (H : SimpleGraph (V × Fin m)) : Prop :=
  IsCover G m H ∧
  (∀ x y : V, G.Adj x y → ∀ i : Fin m, ∃ j : Fin m, H.Adj (x, i) (y, j))

/-- An `m`-fold cover `H` of `G` is conducive to a vertex set `K` if `H` is full and the subcover
induced by `K` admits a canonical labeling. -/
def IsConducive (G : SimpleGraph V) (K : Set V) (m : ℕ) (H : SimpleGraph (V × Fin m)) : Prop :=
  IsFullCover G m H ∧
  ∃ φ : V → Equiv.Perm (Fin m),
    ∀ u ∈ K, ∀ v ∈ K, G.Adj u v →
      ∀ i j : Fin m, H.Adj (u, i) (v, j) ↔ φ u i = φ v j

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

/-- The `K`-canonical DP color function `P'_DP(G, K, m)`: the least number of DP-colorings of an
`m`-fold cover of `G` conducive to `K`. -/
noncomputable def kCanonicalDPColorFn (G : SimpleGraph V) (K : Set V) (m : ℕ) : ℕ :=
  sInf (numColorings '' {H : SimpleGraph (V × Fin m) | IsConducive G K m H})

theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.Connected →
      ∀ (K : Finset V), G.IsClique (K : Set V) → 3 ≤ K.card →
        ∃ N : ℕ, 1 ≤ N ∧ ∀ m : ℕ, N ≤ m →
          kCanonicalDPColorFn G (K : Set V) m = dpColorFn G m := by
  sorry

end OMA.S_arxiv_2112_05316_c3
