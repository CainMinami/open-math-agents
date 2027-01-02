-- corrects: arxiv-1809.08330
import Mathlib

/-!
A. Carpentier, S. Delattre, E. Roquain, N. Verzelen, "Estimating minimum effect with outlier selection",
https://arxiv.org/abs/1809.08330
Credit: @pankajarm
Partial answer on false discovery rate control for the rescaled Benjamini-Hochberg procedure `BH_α(u, s)` of Section 5.3. The
observations `Y_i` are independent, those with `i ∈ H₀` have law `N(θ, σ²)`, the others have any law. We prove:
(1) with the true scaling `(θ, σ)` the rate is exactly `α n₀ / n` (the result of Benjamini, Hochberg and Yekutieli quoted there);
(2) for `α ≤ 1/2` and any fixed upper-biased scaling `u ≥ θ`, `s ≥ σ`, the rate is at most `α n₀ / n`.
Not covered: scalings `(u, s)` computed from the same data, which is Theorem 5.2 of the paper, and the power statement (53).
-/

namespace OMA.S_arxiv_1809_08330_c2

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The upper tail `1 - Φ` of the standard normal law. -/
noncomputable def upperTail (x : ℝ) : ℝ := 1 - cdf (gaussianReal 0 1) x

/-- The rescaled p-value `p_i(u, s) = (1 - Φ)((Y_i - u) / s)`. -/
noncomputable def pval {n : ℕ} (u s : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ := upperTail ((y i - u) / s)

open Classical in
/-- The number of p-values that are at most `t`. -/
noncomputable def count {n : ℕ} (p : Fin n → ℝ) (t : ℝ) : ℕ := (Finset.univ.filter fun i => p i ≤ t).card

open Classical in
/-- The rejection number `max {k ∈ {0, ..., n} : p_(k) ≤ α k / n}`; here `p_(k) ≤ t` says that at least `k` p-values are
at most `t`. -/
noncomputable def rejections {n : ℕ} (α : ℝ) (p : Fin n → ℝ) : ℕ :=
  Nat.findGreatest (fun k => k ≤ count p (α * k / n)) n

open Classical in
/-- The Benjamini-Hochberg procedure: the set of selected indices. -/
noncomputable def BH {n : ℕ} (α : ℝ) (p : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => p i ≤ α * rejections α p / n

/-- The false discovery proportion `|R ∩ H₀| / max(|R|, 1)`. -/
noncomputable def FDP {n : ℕ} (H₀ R : Finset (Fin n)) : ℝ := ((R ∩ H₀).card : ℝ) / (max R.card 1 : ℕ)

theorem main : ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Fin n → Ω → ℝ) (H₀ : Finset (Fin n)) (θ : ℝ) (σ : ℝ≥0) (α : ℝ),
    (∀ i, Measurable (Y i)) → iIndepFun Y P → 0 < σ → (∀ i ∈ H₀, P.map (Y i) = gaussianReal θ (σ ^ 2)) →
    0 < α → α < 1 →
    ∫ ω, FDP H₀ (BH α (pval θ σ fun i => Y i ω)) ∂P = α * H₀.card / n ∧
    (α ≤ 1 / 2 → ∀ u s : ℝ, θ ≤ u → (σ : ℝ) ≤ s →
      ∫ ω, FDP H₀ (BH α (pval u s fun i => Y i ω)) ∂P ≤ α * H₀.card / n) := by sorry

end OMA.S_arxiv_1809_08330_c2
