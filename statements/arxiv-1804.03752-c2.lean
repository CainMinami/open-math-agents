-- corrects: arxiv-1804.03752
import Mathlib

/-!
# Spectral lower bounds for the clique and chromatic numbers of a graph

Source: https://arxiv.org/abs/1804.03752
Authors: Clive Elphick and Pawel Wocjan
Credit: @yhay81

This corrected edition expands `arxiv-1804.03752` from the triangle-free case alone to
the core self-contained spectral graph theory results proved and cited across Sections 1–4:

1. **Section 3.1 (parent verbatim):** for every finite nonempty triangle-free graph `G`,
   `n / (n - √s⁺) ≤ ω(G)`, where `s⁺` is the sum of the squares of the positive eigenvalues
   of the adjacency matrix `A(G)` (counted with multiplicity via `charpoly` roots).
2. **Section 1 trace identities:** `s⁺ + s⁻ = 2|E(G)|`, `∑ μ_i = 0`, and
   `∑ μ_i³ = tr(A(G)³) = 6 t(G)` where `t(G)` is the number of triangles in `G`.
3. **Section 2, Ando–Lin inertial bounds (2015):** for every `q`-colorable finite graph `G`,
   `s⁺ ≤ (q - 1) s⁻` and `s⁻ ≤ (q - 1) s⁺`, yielding `1 + s⁺ / s⁻ ≤ q` and
   `2|E| / (2|E| - s⁺) ≤ q` when `s⁻ > 0`, and `1 + s⁻ / s⁺ ≤ q` when `s⁺ > 0`.
4. **Section 2, Wu–Elphick (2017) sharpening of Stanley's bound:** for every finite graph `G`,
   `√s⁺ ≤ (√(8|E(G)| + 1) - 1) / 2`.
5. **Section 3.2, weakly perfect graphs:** if `G` is nonempty and `G.Colorable G.cliqueNum`
   (in particular whenever `χ(G) = ω(G)`), then `n / (n - √s⁺) ≤ ω(G)`.
6. **Section 3, complete regular multipartite graphs (exactness):** for `r ≥ 1` and `t ≥ 1`,
   the complete `r`-partite graph `K(r, t)` with parts of size `t` satisfies
   `s⁺ = ((r - 1) t)²`, `ω = r`, and `n / (n - √s⁺) = r = ω`.
7. **Section 3.3, Kneser graphs `KG_{p, 2}` (`p ≥ 4`):** `KG_{p, 2}` has `C(p, 2)` vertices,
   clique number `⌊p / 2⌋`, `s⁺ = C(p - 2, 2)² + (C(p, 2) - p)`, and satisfies
   `n / (n - √s⁺) ≤ (p - 1) / 2 ≤ ω(KG_{p, 2})`.
8. **Sections 3–4, Motzkin–Straus, Turán, Wilf, and Nikiforov bounds:** for every finite
   nonempty graph `G`, the Motzkin–Straus inequality holds on the probability simplex,
   implying Turán's bound `n / (n - 2|E| / n) ≤ ω(G)`, Wilf's bound `n / (n - μ₁) ≤ ω(G)`,
   and Nikiforov's bound `2|E| / (2|E| - μ₁²) ≤ ω(G)` (for `|E| > 0`), where `μ₁` is the
   largest eigenvalue of `A(G)`.

Not covered: the open Conjecture 1 (`n / (n - √s⁺) ≤ ω(G)` for arbitrary graphs), the
asymptotic Erdős–Rényi almost-all-graphs argument of Section 3.4, and external background
bounds cited in Section 2 (`χ ≤ 2m / √s⁺`, Hong's bound, Favaron–Mahéo–Saclé, Caro–Wei).
This docstring states the results above and does not assert the open conjecture.
-/

open scoped BigOperators Classical

namespace OMA.S_arxiv_1804_03752_c2

/-- `s⁺`: sum of the squares of the positive eigenvalues of `A(G)` (parent verbatim). -/
noncomputable def sPlus {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  ((((G.adjMatrix ℝ).charpoly.roots).filter fun r => 0 < r).map fun r => r ^ 2).sum

/-- `s⁻`: sum of the squares of the negative eigenvalues of `A(G)`. -/
noncomputable def sMinus {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  ((((G.adjMatrix ℝ).charpoly.roots).filter fun r => r < 0).map fun r => r ^ 2).sum

/-- Largest eigenvalue `μ₁` of the real symmetric adjacency matrix `A(G)` (for nonempty `V`). -/
noncomputable def largestAdjEig {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Complete regular `r`-partite graph with `t` vertices in each part. -/
def completeRegMultipartite (r t : ℕ) : SimpleGraph (Fin r × Fin t) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Kneser graph `KG_{p, 2}` on the `2`-element subsets of `Fin p`. -/
def kneser2 (p : ℕ) : SimpleGraph {s : Finset (Fin p) // s.card = 2} where
  Adj s t := Disjoint s.1 t.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun s h => by
    have hcard := s.2
    have hempty : s.1 = ∅ := disjoint_self.mp h
    simp [hempty] at hcard⟩

/-- Core self-contained spectral graph theory results from Elphick and Wocjan
(arXiv:1804.03752). -/
theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj], G.CliqueFree 3 →
        (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - Real.sqrt (sPlus G)) ≤ G.cliqueNum) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        sPlus G + sMinus G = 2 * (G.edgeFinset.card : ℝ) ∧
        ((G.adjMatrix ℝ).charpoly.roots).sum = 0 ∧
        (((G.adjMatrix ℝ).charpoly.roots).map fun r => r ^ 3).sum =
          ((G.adjMatrix ℝ) ^ 3).trace ∧
        ((G.adjMatrix ℝ) ^ 3).trace =
          6 * ((Finset.univ.filter fun T : Finset V => G.IsNClique 3 T).card : ℝ)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ),
        G.Colorable q →
        sPlus G ≤ ((q : ℝ) - 1) * sMinus G ∧
        sMinus G ≤ ((q : ℝ) - 1) * sPlus G ∧
        (0 < sMinus G →
          1 + sPlus G / sMinus G ≤ (q : ℝ) ∧
          2 * (G.edgeFinset.card : ℝ) / (2 * (G.edgeFinset.card : ℝ) - sPlus G) ≤ (q : ℝ)) ∧
        (0 < sPlus G → 1 + sMinus G / sPlus G ≤ (q : ℝ))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Real.sqrt (sPlus G) ≤ (Real.sqrt (8 * (G.edgeFinset.card : ℝ) + 1) - 1) / 2) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj], G.Colorable G.cliqueNum →
        (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - Real.sqrt (sPlus G)) ≤ G.cliqueNum) ∧
    (∀ r t : ℕ, 1 ≤ r → 1 ≤ t →
        sPlus (completeRegMultipartite r t) = (((r - 1) * t : ℕ) : ℝ) ^ 2 ∧
        (completeRegMultipartite r t).cliqueNum = r ∧
        (Fintype.card (Fin r × Fin t) : ℝ) /
          ((Fintype.card (Fin r × Fin t) : ℝ) - Real.sqrt (sPlus (completeRegMultipartite r t))) =
          (r : ℝ)) ∧
    (∀ p : ℕ, 4 ≤ p →
        Fintype.card {s : Finset (Fin p) // s.card = 2} = p.choose 2 ∧
        (kneser2 p).cliqueNum = p / 2 ∧
        sPlus (kneser2 p) =
          (((p - 2).choose 2 : ℕ) : ℝ) ^ 2 + ((p.choose 2 - p : ℕ) : ℝ) ∧
        (Fintype.card {s : Finset (Fin p) // s.card = 2} : ℝ) /
          ((Fintype.card {s : Finset (Fin p) // s.card = 2} : ℝ) - Real.sqrt (sPlus (kneser2 p))) ≤
          ((p : ℝ) - 1) / 2 ∧
        (Fintype.card {s : Finset (Fin p) // s.card = 2} : ℝ) /
          ((Fintype.card {s : Finset (Fin p) // s.card = 2} : ℝ) - Real.sqrt (sPlus (kneser2 p))) ≤
          ((kneser2 p).cliqueNum : ℝ)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj],
        (∀ p : V → ℝ, (∀ v, 0 ≤ p v) → ∑ v, p v = 1 →
          (∑ u : V, ∑ v : V, if G.Adj u v then p u * p v else 0) / 2 ≤
            ((G.cliqueNum : ℝ) - 1) / (2 * (G.cliqueNum : ℝ))) ∧
        (Fintype.card V : ℝ) /
          ((Fintype.card V : ℝ) - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ≤
          (G.cliqueNum : ℝ) ∧
        (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - largestAdjEig G) ≤ (G.cliqueNum : ℝ) ∧
        (0 < G.edgeFinset.card →
          2 * (G.edgeFinset.card : ℝ) /
            (2 * (G.edgeFinset.card : ℝ) - (largestAdjEig G) ^ 2) ≤ (G.cliqueNum : ℝ))) := by
  sorry

end OMA.S_arxiv_1804_03752_c2
