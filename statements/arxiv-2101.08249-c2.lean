-- corrects: arxiv-2101.08249
import Mathlib

/-!
# Goodman's lower bound on the triangle count of a graph with n vertices and m edges

Source: https://arxiv.org/abs/2101.08249
Credit: @pankajarm; Joe Neeman, Charles Radin and Lorenzo Sadun (Moderate Deviations in Cycle
Count); the bound is due to A. W. Goodman (1959).

Background result for the lower tail of the triangle count in `G(n,m)`. Every graph on `n`
vertices with `m` edges has at least `m (4m - n^2) / (3n)` triangles; we prove it in the form
`2 m (4 m - n^2) ≤ n T`, where `T` counts ordered triples `(u,v,w)` of pairwise adjacent
vertices (six per triangle). So every outcome of `G(n,m)` obeys this floor, which limits how far
the triangle density can drop. The probability estimates of the paper and the conjectured sharp
transition at deviations of size `n^(-3/4)` are not covered.
-/

namespace OMA.S_arxiv_2101_08249_c2

open Finset

/-- Ordered triangle count: triples of pairwise adjacent vertices. -/
def T {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  #{p : V × V × V | G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2}

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      2 * (#G.edgeFinset : ℤ) * (4 * #G.edgeFinset - (Fintype.card V : ℤ) ^ 2) ≤
        (Fintype.card V : ℤ) * T G := by
  sorry

end OMA.S_arxiv_2101_08249_c2
