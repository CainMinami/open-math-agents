-- corrects: arxiv-1910.02916
import Mathlib

/-!
# Generalized Hölder inequalities and hypergraph density lemma for upper tails

Source: Yang P. Liu and Yufei Zhao, *On the upper tail problem for random hypergraphs*,
https://arxiv.org/abs/1910.02916v2, Section 4 (`\numberwithin{theorem}{section}`):
- Theorem 4.1 (`\label{thm:holder}`): Generalized Hölder's inequality on finite products of
  probability spaces.
- Corollary 4.2 (`\label{cor:holder-bounded}`): Bounded-degree hypergraph form.
- Corollary 4.3 (`\label{cor:holder-clique}`): Complete `r`-uniform hypergraph (clique) form.
- Lemma 4.9 (`\label{lemma:graphtheory2}`): Degree-reduction lemma for `r`-graphs on `k`
  vertices other than `K_k^{(r)}` and `S_k^{(r)}` (`k > r ≥ 2`).
- Corollary 4.10 (`\label{lemma:graphtheory}`): Strict edge-to-degree ratio increase for
  `k > r ≥ 3`.

Parent formalization: `statements/arxiv-1910.02916.lean` (flagged on 2026-12-13, PR 206359,
because it formalized only the three-variable optimization in Example 3.9, `\label{ex:quad}`).
Credit: @yhay81.

Why `arxiv-1910.02916` was flagged: it omitted the paper's general theorems in favor of a
single three-variable optimization example.

This corrected edition states Theorem 4.1, Corollary 4.2, Corollary 4.3, Lemma 4.9, and
Corollary 4.10 of arXiv:1910.02916v2:
1. Theorem 4.1 is stated for `ENNReal`-valued measurable functions on `Measure.pi μ` with
   arbitrary probability spaces `(Ω i, μ i)`, subsets `A : Fin m → Finset (Fin n)`, and
   exponents `p : Fin m → ℝ` satisfying `1 ≤ p j` and `∑_{j : i ∈ A j} (p j)⁻¹ ≤ 1`.
2. Corollaries 4.2 and 4.3 restrict the product measure to `Set.univ.pi B` (or `Set.univ.pi
   (fun _ => B)`) and index edge coordinates via `Finset.orderEmbOfFin` (which covers symmetric
   `U` without needing symmetry as an extra hypothesis).
3. Lemma 4.9 and Corollary 4.10 use `completeHyper k r = Finset.univ.powersetCard r`,
   `maxDeg G`, and `isStar k r G`.

Not covered: Theorem 1.2 / Theorem 2.3 (asymptotic rate function for `G_{n,p}^{(r)}` and
convergence of the entropic variational problem `φ`), Propositions 3.10–3.11 (counterexample
3-graph), Theorem 7.2 (Eldan's LDP), Theorem 7.4 (Gaussian width bound), and the three-variable
optimization of Example 3.9 from the parent statement.
-/

namespace OMA.S_arxiv_1910_02916_c2

open scoped BigOperators ENNReal
open MeasureTheory

/-- Maximum vertex degree of a finite hypergraph `G` on `Fin k`. -/
def maxDeg {k : ℕ} (G : Finset (Finset (Fin k))) : ℕ :=
  Finset.univ.sup fun v : Fin k => (G.filter fun e => v ∈ e).card

/-- The complete `r`-uniform hypergraph `K_k^{(r)}` on `Fin k`. -/
def completeHyper (k r : ℕ) : Finset (Finset (Fin k)) :=
  (Finset.univ : Finset (Fin k)).powersetCard r

/-- `G` is the `r`-uniform star `S_k^{(r)}` centered at some vertex `v ∈ Fin k`. -/
def isStar (k r : ℕ) (G : Finset (Finset (Fin k))) : Prop :=
  ∃ v : Fin k, G = (completeHyper k r).filter fun e => v ∈ e

/-- Theorem 4.1, Corollaries 4.2–4.3, Lemma 4.9, and Corollary 4.10 of arXiv:1910.02916v2. -/
theorem main :
    (∀ (n m : ℕ) (Ω : Fin n → Type) [∀ i, MeasurableSpace (Ω i)]
        (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
        (A : Fin m → Finset (Fin n)) (p : Fin m → ℝ)
        (f : (j : Fin m) → (∀ i : ↥(A j), Ω i.1) → ℝ≥0∞),
        (∀ j, 1 ≤ p j) →
        (∀ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i ∈ A j), (p j)⁻¹ ≤ 1) →
        (∀ j, Measurable (f j)) →
        ∫⁻ x : (∀ i : Fin n, Ω i), ∏ j : Fin m, f j (fun i => x i.1) ∂(Measure.pi μ) ≤
          ∏ j : Fin m,
            (∫⁻ y : (∀ i : ↥(A j), Ω i.1), (f j y) ^ p j
              ∂(Measure.pi fun i => μ i.1)) ^ (p j)⁻¹) ∧
    (∀ (n r Δ : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (H : Finset (Finset (Fin n))) (he : ∀ e ∈ H, e.card = r)
        (hΔ : 1 ≤ Δ) (hdeg : maxDeg H ≤ Δ)
        (B : Fin n → Set Ω) (hB : ∀ v, MeasurableSet (B v))
        (U : (Fin r → Ω) → ℝ≥0∞) (hU : Measurable U),
        ∫⁻ x in Set.univ.pi B,
            ∏ e : ↥H, U (fun k => x ((e.1.orderEmbOfFin (he e.1 e.2)) k))
            ∂(Measure.pi fun _ : Fin n => μ) ≤
          ∏ e : ↥H,
            (∫⁻ y in Set.univ.pi (fun k => B ((e.1.orderEmbOfFin (he e.1 e.2)) k)),
              (U y) ^ (Δ : ℝ) ∂(Measure.pi fun _ : Fin r => μ)) ^ ((Δ : ℝ)⁻¹)) ∧
    (∀ (k r : ℕ) (hk : 1 ≤ r) (hrk : r ≤ k)
        (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : Set Ω) (hB : MeasurableSet B)
        (U : (Fin r → Ω) → ℝ≥0∞) (hU : Measurable U),
        ∫⁻ x in Set.univ.pi (fun _ : Fin k => B),
            ∏ e : ↥(completeHyper k r),
              U (fun j => x ((e.1.orderEmbOfFin (Finset.mem_powersetCard.mp e.2).2) j))
            ∂(Measure.pi fun _ : Fin k => μ) ≤
          (∫⁻ y in Set.univ.pi (fun _ : Fin r => B),
            (U y) ^ (((k - 1).choose (r - 1) : ℕ) : ℝ)
            ∂(Measure.pi fun _ : Fin r => μ)) ^ ((k : ℝ) / r)) ∧
    (∀ (k r : ℕ), 2 ≤ r → r < k → ∀ G : Finset (Finset (Fin k)),
        G ⊆ completeHyper k r → G.Nonempty → G ≠ completeHyper k r → ¬ isStar k r G →
        ∃ G' ⊆ G,
          (k - 1).choose (r - 1) * G'.card > ((k - 1).choose (r - 1) - 1) * G.card ∧
          maxDeg G' ≤ (k - 1).choose (r - 1) - 1) ∧
    (∀ (k r : ℕ), 3 ≤ r → r < k → ∀ G : Finset (Finset (Fin k)),
        G ⊆ completeHyper k r → G.Nonempty → G ≠ completeHyper k r → ¬ isStar k r G →
        ∃ G' ⊆ G,
          (G'.card : ℚ) / max 2 (maxDeg G') > (G.card : ℚ) / (k - 1).choose (r - 1)) := by
  sorry

end OMA.S_arxiv_1910_02916_c2
