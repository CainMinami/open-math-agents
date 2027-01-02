-- corrects: mo-381756
import Mathlib

/-!
# p-adic identities for chromatic-polynomial coefficients of forests (MO 381756)

Source: https://mathoverflow.net/questions/381756
Credit: @jaredwilder, @yhay81

The post asks for p-adic identities for coefficients of the chromatic polynomial
`P(G, X)` of a graph `G`. The parent statement `mo-381756` bypassed graphs altogether,
defining `forestChromatic c n := X^c * (X - 1)^n` directly as a polynomial without
defining a graph, a forest, or the chromatic polynomial.

This corrected edition `mo-381756-c2` defines the chromatic polynomial `chromaticPoly G`
of any finite simple graph `G` via Whitney's subgraph expansion
`P(G, X) = ∑_{A ⊆ E(G)} (-1)^{|A|} X^{c(V, A)}`, and states for every finite acyclic
graph (forest) `G` with `c = Nat.card G.ConnectedComponent` components and
`n = G.edgeFinset.card` edges:
1. `chromaticPoly G = Polynomial.X ^ c * (Polynomial.X - 1) ^ n`.
2. For every prime `p`, `k ≤ n`, and `Nat.log p n < b`, the `p`-adic valuation of the
   coefficient `|(chromaticPoly G).coeff (c + (n - k))|` equals the number of base-`p`
   carries in `k + (n - k)` (Kummer's theorem).

Not covered: chromatic polynomials of non-acyclic graphs with cycles.
-/

namespace OMA.S_mo_381756_c2

open Finset Polynomial

/-- The spanning subgraph with edge set `A`. -/
def spanningSubgraph {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (A : Set (Sym2 V))

/-- The number of connected components of the spanning subgraph `(V, A)`. -/
noncomputable def numComponents {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset (Sym2 V)) : ℕ :=
  Nat.card (spanningSubgraph A).ConnectedComponent

/-- The chromatic polynomial `P(G, X) = ∑_{A ⊆ E(G)} (-1)^{|A|} X^{c(V, A)}` in `ℤ[X]`. -/
noncomputable def chromaticPoly {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ[X] :=
  ∑ A ∈ G.edgeFinset.powerset, (-1 : ℤ[X]) ^ A.card * X ^ numComponents A

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsAcyclic →
      let c := Nat.card G.ConnectedComponent
      let n := G.edgeFinset.card
      chromaticPoly G = X ^ c * (X - 1) ^ n ∧
      ∀ (p k b : ℕ), p.Prime → k ≤ n → Nat.log p n < b →
        padicValNat p (Int.natAbs ((chromaticPoly G).coeff (c + (n - k)))) =
        ((Finset.Ico 1 b).filter (fun i => p ^ i ≤ k % p ^ i + (n - k) % p ^ i)).card := by
  sorry

end OMA.S_mo_381756_c2
