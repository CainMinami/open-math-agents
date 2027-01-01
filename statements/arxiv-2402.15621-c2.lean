-- corrects: arxiv-2402.15621
import Mathlib

/-!
# Steiner distance nullvectors of trees for even order

Source: Joshua Cooper and Gabrielle Tauscheck, *A Generalization of the
Graham-Pollak Tree Theorem to Even-Order Steiner Distance*,
https://arxiv.org/abs/2402.15621 (Section 1 definitions; Section 2,
Proposition 2.1, Propositions 2.2-2.4, and Theorem 2.5).

Review context: content/open_review.json (PR #179251, 2026-12-13) flags that
parent arxiv-2402.15621 only formalized Proposition 2.1 (adjacent-row
difference of a contracted Steiner distance tensor) rather than addressing
the paper's Steiner distance hyperdeterminant / nullvector theorem or the
conjecture that the order-k Steiner distance hyperdeterminant of an n-vertex
tree depends only on k and n.

This corrected edition states four parts together:

1. Parent Proposition 2.1 verbatim (`cutDistance`, `contracted` over any
   commutative ring `K`).
2. The exact tree characterization of `steinerDist`: for any finite tree `T`
   and any nonempty tuple `s : Fin k → V`, the minimum number of edges of a
   connected subgraph of `T` containing all vertices `s i` equals the number
   of edges `e ∈ T.edgeSet` whose deletion disconnects some pair `s i, s j`.
3. Refutation of Theorem 2.5 over `ℂ` (the paper's stated field): for even
   order `k = 6` and every tree `T` on `351` vertices, there exists a nonzero
   complex vector `x : Fin 351 → ℂ` with `∑ u, x u = 1` such that every
   partial derivative of the Steiner polynomial `steinerPoly ℂ T 6` vanishes
   at `x` (and equivalently every contracted entry
   `∑ w, steinerDist T (Fin.cons u w) * ∏ i, x (w i)` vanishes). Concretely,
   root `T` at `0` and assign to the `350` non-root vertices (via a bijection)
   `31` copies of `(1 + ζ)⁻¹`, `31` copies of `(1 + ζ²)⁻¹`, and `288` copies
   of `1/2`, where `ζ = exp(2πi/5)`; defining `x v = s v - ∑ c, s c` over the
   children `c` of `v` (with `s 0 = 1`) puts each edge cut sum `s_e` in
   `{(1 + ζ)⁻¹, (1 + ζ²)⁻¹, 1/2}`, so `s_e⁵ = (1 - s_e)⁵` and
   `∑_e (1 - s_e⁵) = 31(-9) + 288(31/32) = 0`. Proposition 2.2 of the paper
   fails over `ℂ` because `a^(k-1) = b^(k-1)` with odd `k - 1` does not force
   `a = b` in `ℂ`; Theorem 2.5 also invokes `D₁ p_{T'}(x') = 0` on the reduced
   tree without proving `x'` is a nullvector of `T'`.
4. The corrected vanishing theorems (fixing both flaws): for every finite
   tree `T` on at least `2` vertices, (a) for every even `k ≥ 2`, the only
   real Steiner nullvector `x : V → ℝ` is `x = 0`, and (b) for `k = 4`, the
   only complex Steiner nullvector `x : V → ℂ` is `x = 0`.

Conventions:
- `steinerDist T s` follows Definition 1.2 verbatim: the infimum of
  `H.edgeSet.ncard` over connected subgraphs `H : T.Subgraph` containing every
  `s i` (allowing repeated vertices in `s`).
- `steinerPoly K T k` follows Definition 1.3 verbatim as an element of
  `MvPolynomial V K`, with partial derivatives given by `MvPolynomial.pderiv`.

Not covered:
- The Gelfand-Kapranov-Zelevinsky hyperdeterminant polynomial itself
  (Theorem 1.1 of the paper, citing Gelfand-Kapranov-Zelevinsky Theorem 1.3) is not formalized in Mathlib; over `ℂ` we state
  the equivalent Jacobian vanishing condition `∇ p_T(x) = 0` directly.
- Whether the value of the nonzero order-`k` Steiner distance hyperdeterminant
  depends only on `(k, n)` when no complex nullvector exists (for example,
  `k = 4` or `k = 6` with `n < 351`) is not settled here.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2402_15621_c2

def cutDistance {E V K : Type} [Fintype E] [CommRing K] {k : ℕ}
    (c : E → V → Bool) (u v : V) (z : Fin k → V) : K :=
  ∑ e : E, if c e u = c e v ∧ (∀ i, c e (z i) = c e v) then 0 else 1

noncomputable def contracted {E V K : Type} [Fintype E] [Fintype V] [CommRing K] (k : ℕ)
    (c : E → V → Bool) (x : V → K) (u v : V) : K :=
  ∑ z : Fin k → V, cutDistance c u v z * ∏ i, x (z i)

noncomputable def steinerDist {V : Type} (T : SimpleGraph V) {k : ℕ}
    (s : Fin k → V) : ℕ :=
  sInf {m : ℕ | ∃ H : T.Subgraph, H.Connected ∧ (∀ i, s i ∈ H.verts) ∧ H.edgeSet.ncard = m}

noncomputable def steinerPoly {V : Type} [Fintype V] (K : Type) [CommRing K]
    (T : SimpleGraph V) (k : ℕ) : MvPolynomial V K :=
  ∑ s : Fin k → V, MvPolynomial.C (steinerDist T s : K) * ∏ i : Fin k, MvPolynomial.X (s i)

theorem main :
    (∀ (E V K : Type) [Fintype E] [Fintype V] [CommRing K],
      ∀ (k : ℕ) (c : E → V → Bool) (x : V → K) (e : E) (u w : V),
        c e u ≠ c e w → (∀ f : E, f ≠ e → c f u = c f w) →
        ∀ v : V, contracted k c x u v - contracted k c x w v =
          (if c e u = c e v then -1 else 1) *
            (∑ a : V, if c e a = c e v then x a else 0) ^ k) ∧
    (∀ (V : Type) [Fintype V] (T : SimpleGraph V),
      T.IsTree → ∀ (k : ℕ), 1 ≤ k → ∀ (s : Fin k → V),
        steinerDist T s =
          {e ∈ T.edgeSet | ∃ i j : Fin k, ¬ (T.deleteEdges {e}).Reachable (s i) (s j)}.ncard) ∧
    (∀ (T : SimpleGraph (Fin 351)),
      T.IsTree →
        ∃ x : Fin 351 → ℂ,
          x ≠ 0 ∧
          (∑ u : Fin 351, x u) = 1 ∧
          (∀ u : Fin 351,
            MvPolynomial.eval x (MvPolynomial.pderiv u (steinerPoly ℂ T 6)) = 0) ∧
          (∀ u : Fin 351,
            (∑ w : Fin 5 → Fin 351,
              (steinerDist T (Fin.cons u w) : ℂ) * ∏ i : Fin 5, x (w i)) = 0)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V),
      T.IsTree → 2 ≤ Fintype.card V →
        (∀ (k : ℕ), Even k → 2 ≤ k → ∀ (x : V → ℝ),
          (∀ u : V, MvPolynomial.eval x (MvPolynomial.pderiv u (steinerPoly ℝ T k)) = 0) ↔
            x = 0) ∧
        (∀ (x : V → ℂ),
          (∀ u : V, MvPolynomial.eval x (MvPolynomial.pderiv u (steinerPoly ℂ T 4)) = 0) ↔
            x = 0)) := by
  sorry

end OMA.S_arxiv_2402_15621_c2
