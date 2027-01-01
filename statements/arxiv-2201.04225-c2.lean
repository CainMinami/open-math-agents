-- corrects: arxiv-2201.04225
import Mathlib

/-!
# Far vertices, algebraic connectivity, and the Laplacian spread of graphs

Source: https://arxiv.org/abs/2201.04225
Authors: Wayne Barrett, Emily Evans, H. Tracy Hall, and Mark Kempton
Credit: @yhay81

This corrected edition expands `arxiv-2201.04225` from Proposition 2.1 alone to
the core self-contained spectral and analytic results across Sections 1 through 4
and the Appendix:

1. **Proposition 2.1 (`prop:comp`, parent verbatim):** for every finite simple
   graph `G` on `Fin n`, `|D(G)| + |D(Gᶜ)| ≤ n`, where `D(G)` is the set of
   vertices having some vertex at extended distance at least `3`.
2. **Lemma A.1 (`lem:decr`):** for `n ≥ 2`, the conjectured algebraic
   connectivity lower bound
   `f_n(k) = (n - k + 1 - √((n - k + 1)^2 - 4(n - 2k))) / 2`
   is strictly decreasing on `[0, n / 2]`.
3. **Lemma A.2 (`lem:concavedown`) and nonnegativity of `g_n`:** for `n ≥ 3`,
   `g_n(k) = f_n(k) + f_n((n - 2k) / 2) - 1` vanishes at `0` and `n / 2`, is
   strictly concave on `[0, n / 2]`, and hence is nonnegative on `[0, n / 2]`.
4. **Theorem 2.2 (`thm:conj_impl_spread`):** for `n ≥ 3`, if `G` and `Gᶜ` both
   satisfy the Conjecture 1 bound, then `λ₂(G) + λ₂(Gᶜ) ≥ 1`.
5. **Theorem 2.3:** for `n ≥ 2`, if `G` and `Gᶜ` both satisfy the Conjecture 1
   bound, then `max {λ₂(G), λ₂(Gᶜ)} ≥ 2 - √2`.
6. **Laplacian spectrum basics and complement duality:** the combinatorial
   Laplacian eigenvalues `0 = λ_0 ≤ λ_1 ≤ ... ≤ λ_{n-1}` (0-indexed) satisfy
   `λ_0 = 0`, `λ_i(G) + λ_{n - i}(Gᶜ) = n` for `1 ≤ i ≤ n - 1` (in particular
   `λ₂(Gᶜ) = n - λ_n(G)` and `λ_n(Gᶜ) = n - λ₂(G)`), and monotonicity under
   edge insertion (Lemma 3.6, `lem:insert`).
7. **Lemma 3.4 (`lem:twins`):** if `S` is an independent set of pairwise twin
   vertices of common degree `d`, then the `d`-eigenspace of the Laplacian has
   dimension at least `|S| - 1`.
8. **No-dominating-edge bound (Das, Corollary `cor:th2`, `cor:th5`, `cor:th7`)
   and Propositions 3.1–3.2 (`prop:diam2`, `prop:diam5`):** if `G` has no
   dominating edge then `λ_n(G) ≤ n - 1`; if `G` has diameter at most `2` then
   `λ₂(G) ≥ 1` and Conjecture 1 holds; if `G` has diameter at least `4` then
   `λ₂(Gᶜ) ≥ 1`; and if `G` has diameter at least `5` (or is disconnected) then
   `|D(G)| = n` and Conjecture 1 holds trivially (`f_n(n / 2) = 0`).
9. **Lemma 4.3 (`lem:4equations`):** for the dandelion cubic
   `p_n(x) = x^3 - (n + 2)x^2 + (3n - 2)x - n` and `φ = (1 + √5) / 2`, every
   `n ≥ 5` satisfies `p_n(2 - φ) = -1`, `p_n(2 - φ + 1 / n) > 0`,
   `p_n(n - 1) = -1`, and `p_n(n - 1 + 1 / n) > 0`, with roots strictly inside
   `(2 - φ, 2 - φ + 1 / n)` and `(n - 1, n - 1 + 1 / n)`.

Not covered: the explicit characteristic polynomials and family verifications
for `G(r, i, j)`, `Ĝ(r, i, j)`, trees, generalized bulls, thick-stemmed
dandelions, and `SE(s)` graphs, as well as the open conjectures of the paper
(Conjectures 1–6). This docstring states the results above and does not assert
open conjectures.
-/

open scoped BigOperators Classical Matrix

namespace OMA.S_arxiv_2201_04225_c2

/-- The vertices of `G` that have some vertex at extended distance at least `3` (parent verbatim). -/
def farSet {V : Type*} (G : SimpleGraph V) : Set V :=
  {v | ∃ x, 3 ≤ G.edist x v}

/-- Combinatorial Laplacian matrix `L(G) = D(G) - A(G)` on `Fin n`. -/
noncomputable def laplacianMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then ((Finset.univ.filter (G.Adj i)).card : ℝ)
    else if G.Adj i j then -1 else 0

/-- Laplacian eigenvalues of `G` sorted in ascending order: `λ_0 ≤ λ_1 ≤ ... ≤ λ_{n-1}`. -/
noncomputable def lapEigAsc {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℝ :=
  have hH : (laplacianMatrix G).IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, laplacianMatrix, Matrix.of_apply]
    by_cases h : a = b
    · subst h; simp
    · have h' : b ≠ a := Ne.symm h
      simp only [h, h', ↓reduceIte]
      by_cases hadj : G.Adj a b
      · simp [hadj, (G.adj_comm a b).mp hadj]
      · simp [hadj, mt (G.adj_comm a b).mpr hadj]
  hH.eigenvalues₀ ⟨n - 1 - i.1, by simp [Fintype.card_fin]; omega⟩

/-- The Conjecture 1 lower bound function `f_n(k)`. -/
noncomputable def fBound (n k : ℝ) : ℝ :=
  (n - k + 1 - Real.sqrt ((n - k + 1) ^ 2 - 4 * (n - 2 * k))) / 2

/-- The spread-gap function `g_n(k) = f_n(k) + f_n((n - 2k)/2) - 1`. -/
noncomputable def gFun (n k : ℝ) : ℝ :=
  fBound n k + fBound n ((n - 2 * k) / 2) - 1

/-- Dandelion characteristic cubic factor `p_n(x) = x^3 - (n + 2)x^2 + (3n - 2)x - n`. -/
def dandPoly (n x : ℝ) : ℝ :=
  x ^ 3 - (n + 2) * x ^ 2 + (3 * n - 2) * x - n

/-- Golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenRatio : ℝ :=
  (1 + Real.sqrt 5) / 2

/-- `G` has no dominating edge if no adjacent pair `{u, v}` dominates all vertices. -/
def HasNoDominatingEdge {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v : Fin n, G.Adj u v → ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w

/-- Core self-contained results of Barrett, Evans, Hall, and Kempton (arXiv:2201.04225). -/
theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (farSet G).ncard + (farSet Gᶜ).ncard ≤ n) ∧
    (∀ n : ℝ, 2 ≤ n → StrictAntiOn (fBound n) (Set.Icc 0 (n / 2))) ∧
    (∀ n : ℝ, 3 ≤ n →
      gFun n 0 = 0 ∧
      gFun n (n / 2) = 0 ∧
      StrictConcaveOn ℝ (Set.Icc 0 (n / 2)) (gFun n) ∧
      ∀ k ∈ Set.Icc 0 (n / 2), 0 ≤ gFun n k) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 3 ≤ n),
      fBound n ((farSet G).ncard / 2 : ℝ) ≤ lapEigAsc G ⟨1, by omega⟩ →
      fBound n ((farSet Gᶜ).ncard / 2 : ℝ) ≤ lapEigAsc Gᶜ ⟨1, by omega⟩ →
      1 ≤ lapEigAsc G ⟨1, by omega⟩ + lapEigAsc Gᶜ ⟨1, by omega⟩) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 2 ≤ n),
      fBound n ((farSet G).ncard / 2 : ℝ) ≤ lapEigAsc G ⟨1, by omega⟩ →
      fBound n ((farSet Gᶜ).ncard / 2 : ℝ) ≤ lapEigAsc Gᶜ ⟨1, by omega⟩ →
      2 - Real.sqrt 2 ≤ max (lapEigAsc G ⟨1, by omega⟩) (lapEigAsc Gᶜ ⟨1, by omega⟩)) ∧
    ((∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 1 ≤ n),
        lapEigAsc G ⟨0, by omega⟩ = 0 ∧ Monotone (lapEigAsc G)) ∧
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (i : Fin n) (hi : 1 ≤ i.1),
        lapEigAsc G i + lapEigAsc Gᶜ ⟨n - i.1, by omega⟩ = (n : ℝ)) ∧
      (∀ (n : ℕ) (G G' : SimpleGraph (Fin n)) (hn : 2 ≤ n), G ≤ G' →
        lapEigAsc G ⟨1, by omega⟩ ≤ lapEigAsc G' ⟨1, by omega⟩)) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (d : ℕ),
      (∀ u ∈ S, (Finset.univ.filter (G.Adj u)).card = d) →
      (∀ u ∈ S, ∀ v ∈ S, ∀ w : Fin n, G.Adj u w ↔ G.Adj v w) →
      S.card - 1 ≤ Module.finrank ℝ
        (LinearMap.ker (Matrix.toLin' (laplacianMatrix G - (d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))))) ∧
    ((∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 1 ≤ n), HasNoDominatingEdge G →
        lapEigAsc G ⟨n - 1, by omega⟩ ≤ (n : ℝ) - 1) ∧
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 2 ≤ n), (∀ u v : Fin n, G.edist u v ≤ 2) →
        1 ≤ lapEigAsc G ⟨1, by omega⟩ ∧
        fBound n ((farSet G).ncard / 2 : ℝ) ≤ lapEigAsc G ⟨1, by omega⟩) ∧
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 2 ≤ n), (∃ u v : Fin n, 4 ≤ G.edist u v) →
        1 ≤ lapEigAsc Gᶜ ⟨1, by omega⟩) ∧
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 2 ≤ n),
        ((∃ u v : Fin n, 5 ≤ G.edist u v) →
          farSet G = Set.univ ∧
          fBound n ((farSet G).ncard / 2 : ℝ) ≤ lapEigAsc G ⟨1, by omega⟩))) ∧
    (∀ n : ℝ, 5 ≤ n →
      dandPoly n (2 - goldenRatio) = -1 ∧
      0 < dandPoly n (2 - goldenRatio + 1 / n) ∧
      dandPoly n (n - 1) = -1 ∧
      0 < dandPoly n (n - 1 + 1 / n) ∧
      (∃ r ∈ Set.Ioo (2 - goldenRatio) (2 - goldenRatio + 1 / n), dandPoly n r = 0) ∧
      (∃ r ∈ Set.Ioo (n - 1) (n - 1 + 1 / n), dandPoly n r = 0)) := by
  sorry

end OMA.S_arxiv_2201_04225_c2
