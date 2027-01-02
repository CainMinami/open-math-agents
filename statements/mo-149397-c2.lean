-- corrects: mo-149397
import Mathlib

/-!
# Tail bounds for averages of independent random variables without finite variance

Source: https://mathoverflow.net/questions/149397 (score 4, 2 answers, 4 question comments,
1 answer comment).
Parent formalization: `statements/mo-149397.lean` (flagged on 2026-11-30 in
`content/open_review.json` as one of 217 statements formalizing only a deterministic inclusion
rather than probabilistic tail bounds). Credit: @Genbox, @yhay81.

Why `mo-149397` was flagged: it stated only the deterministic implication
`t ≤ (∑ i, X i) / n → ∃ i, t ≤ X i` on a finite tuple of reals, without probability spaces,
independence, tail probabilities, truncation, or maximal / Hoffmann-Jørgensen inequalities.

This corrected edition states:
1. The parent deterministic inclusion verbatim.
2. For i.i.d. real random variables `X₁, …, Xₙ` with mean parameter `μ`:
   - The upper-tail union bounds `P((∑ Xᵢ)/n - μ ≥ x) ≤ n P(X₀ ≥ μ + x)` (and strict `>`).
   - The lower-tail product bound `P(X₀ - μ > x)^n ≤ P((∑ Xᵢ)/n - μ > x)` (correcting the
     missing factor in the second question comment, which wrote `(1/n) X_i - μ > x`).
3. Truncated Chebyshev inequalities for i.i.d. a.e.-nonnegative `X₁, …, Xₙ` with `E[X₀] < ∞`
   and no second-moment assumption (addressing the first question comment and the question's
   request to bound the average tail using the individual tail `tail t = P(X₀ > t)`):
   - Via capping `min(Xᵢ, M)`: exact tail-integral identities for the truncation bias
     `δ = ∫_{t > M} tail t dt = μ - E[min(X₀, M)]` and truncated second moment
     `m₂ = ∫_{t ∈ (0, M]} 2t · tail t dt = E[min(X₀, M)²]`, yielding
     `P(|(∑ Xᵢ)/n - μ| ≥ x) ≤ n · tail M + m₂ / (n (x - δ)²)` whenever `0 < M` and `δ < x`.
   - Via indicator truncation `Xᵢ · 1_{Xᵢ ≤ M}`: bias `∫_{X₀ > M} X₀ dP` and second moment
     `∫_{t ∈ (0, M]} 2t (tail t - tail M) dt`.
4. Maximal and Hoffmann-Jørgensen inequalities (addressing the first answer citing
   Hoffmann-Jørgensen, Hitczenko-Montgomery-Smith 2001, and Montgomery-Smith-Pruss 2001) for
   independent real random variables `X₁, …, Xₙ` with partial sums `S_k`:
   - Ottaviani's maximal inequality `(1 - c) P(max_{k ≤ n} |S_k| > t + s) ≤ P(|S_n| > t)`.
   - Lévy's maximal inequality `P(max_{k ≤ n} |S_k| > t) ≤ 2 P(|S_n| > t)` for symmetric `Xᵢ`.
   - General Hoffmann-Jørgensen inequality
     `P(|S_n| > 2t + s) ≤ P(max_i |Xᵢ| > s) + P(max_{k ≤ n} |S_k| > t) · c`
     where `c` bounds `P(|S_n - S_k| > t)`.
   - Symmetric Hoffmann-Jørgensen inequality
     `P(|S_n| > 2t + s) ≤ P(max_i |Xᵢ| > s) + 4 P(|S_n| > t)²`.
5. An explicit infinite-variance witness: the Pareto distribution of exponent `α = 3/2` on
   `(1, ∞)` is a probability measure with exact tail `P(X > x) = x^{-3/2}` for `x ≥ 1`, finite
   mean `3`, infinite second moment, and explicit truncated-Chebyshev bound
   `P(|(∑ Xᵢ)/n - 3| ≥ x) ≤ n M^{-3/2} + (4 M^{1/2} - 3) / (n (x - 2 M^{-1/2})²)` for every
   `M ≥ 1` and `x > 2 M^{-1/2}`.

Not covered:
- Sharp asymptotic large-deviation estimates of Nagaev (1979, Theorem 1.1) cited in the second
  answer, for regularly varying / subexponential tails.
- Exact optimal comparison constants of Hitczenko-Montgomery-Smith (2001) and
  Montgomery-Smith-Pruss (2001).
- Banach-space-valued random variables.
-/

namespace OMA.S_mo_149397_c2

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- Partial sum `∑_{j < k} X j ω` for `X : Fin n → Ω → ℝ`. -/
def partSum {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j : Fin n, if j.val < k then X j ω else 0

/-- Tail probability function `t ↦ (P {ω | t < X ω}).toReal`. -/
noncomputable def tailProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (t : ℝ) : ℝ :=
  (P {ω | t < X ω}).toReal

/-- Pareto distribution with exponent `3/2` supported on `(1, ∞)`. -/
noncomputable def paretoMeasure : Measure ℝ :=
  volume.withDensity (fun x =>
    if 1 < x then ENNReal.ofReal ((3 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ))) else 0)

theorem main :
    /- 1. Parent deterministic inclusion (verbatim) -/
    (∀ n : ℕ, 0 < n → ∀ X : Fin n → ℝ, ∀ t : ℝ,
      t ≤ (∑ i, X i) / n → ∃ i, t ≤ X i) ∧
    /- 2. Union upper bounds and product lower bound for i.i.d. averages -/
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      iIndepFun X P →
      (∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P) →
      ∀ μ x : ℝ,
        P {ω | μ + x ≤ (∑ i, X i ω) / n} ≤ (n : ℝ≥0∞) * P {ω | μ + x ≤ X ⟨0, hn⟩ ω} ∧
        P {ω | μ + x < (∑ i, X i ω) / n} ≤ (n : ℝ≥0∞) * P {ω | μ + x < X ⟨0, hn⟩ ω} ∧
        (P {ω | x < X ⟨0, hn⟩ ω - μ}) ^ n ≤ P {ω | x < (∑ i, X i ω) / n - μ}) ∧
    /- 3a. Truncated Chebyshev via capping min(X, M) and exact tail integrals -/
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      iIndepFun X P →
      (∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P) →
      (∀ᵐ ω ∂P, 0 ≤ X ⟨0, hn⟩ ω) →
      Integrable (X ⟨0, hn⟩) P →
      ∀ M x : ℝ, 0 < M → 0 < x →
        let μ := ∫ ω, X ⟨0, hn⟩ ω ∂P
        let tail := tailProb P (X ⟨0, hn⟩)
        let δ := ∫ t in Set.Ioi M, tail t
        let m2 := ∫ t in Set.Ioc 0 M, 2 * t * tail t
        δ = μ - ∫ ω, min (X ⟨0, hn⟩ ω) M ∂P ∧
        m2 = ∫ ω, (min (X ⟨0, hn⟩ ω) M) ^ 2 ∂P ∧
        (δ < x →
          P {ω | x ≤ |(∑ i, X i ω) / n - μ|} ≤
            ENNReal.ofReal ((n : ℝ) * tail M + m2 / ((n : ℝ) * (x - δ) ^ 2)))) ∧
    /- 3b. Truncated Chebyshev via indicator X · 1_{X ≤ M} -/
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      iIndepFun X P →
      (∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P) →
      (∀ᵐ ω ∂P, 0 ≤ X ⟨0, hn⟩ ω) →
      Integrable (X ⟨0, hn⟩) P →
      ∀ M x : ℝ, 0 < M → 0 < x →
        let μ := ∫ ω, X ⟨0, hn⟩ ω ∂P
        let tail := tailProb P (X ⟨0, hn⟩)
        let δ := ∫ ω in {ω | M < X ⟨0, hn⟩ ω}, X ⟨0, hn⟩ ω ∂P
        let m2 := ∫ t in Set.Ioc 0 M, 2 * t * (tail t - tail M)
        m2 = ∫ ω in {ω | X ⟨0, hn⟩ ω ≤ M}, (X ⟨0, hn⟩ ω) ^ 2 ∂P ∧
        (δ < x →
          P {ω | x ≤ |(∑ i, X i ω) / n - μ|} ≤
            ENNReal.ofReal ((n : ℝ) * tail M + m2 / ((n : ℝ) * (x - δ) ^ 2)))) ∧
    /- 4a. Ottaviani's maximal inequality -/
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      iIndepFun X P →
      ∀ (t s : ℝ) (c : ℝ≥0∞), 0 ≤ t → 0 ≤ s →
        (∀ k ≤ n, P {ω | s < |partSum X n ω - partSum X k ω|} ≤ c) →
        (1 - c) * P {ω | ∃ k ≤ n, t + s < |partSum X k ω|} ≤
          P {ω | t < |partSum X n ω|}) ∧
    /- 4b. Lévy's maximal inequality for symmetric independent summands -/
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      iIndepFun X P →
      (∀ i, P.map (X i) = P.map (fun ω => -X i ω)) →
      ∀ t : ℝ, 0 ≤ t →
        P {ω | ∃ k ≤ n, t < |partSum X k ω|} ≤ 2 * P {ω | t < |partSum X n ω|}) ∧
    /- 4c. General Hoffmann-Jørgensen inequality -/
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      iIndepFun X P →
      ∀ (t s : ℝ) (c : ℝ≥0∞), 0 ≤ t → 0 ≤ s →
        (∀ k ≤ n, P {ω | t < |partSum X n ω - partSum X k ω|} ≤ c) →
        P {ω | 2 * t + s < |partSum X n ω|} ≤
          P {ω | ∃ i : Fin n, s < |X i ω|} +
          P {ω | ∃ k ≤ n, t < |partSum X k ω|} * c) ∧
    /- 4d. Symmetric Hoffmann-Jørgensen inequality -/
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      iIndepFun X P →
      (∀ i, P.map (X i) = P.map (fun ω => -X i ω)) →
      ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
        P {ω | 2 * t + s < |partSum X n ω|} ≤
          P {ω | ∃ i : Fin n, s < |X i ω|} +
          4 * (P {ω | t < |partSum X n ω|}) ^ 2) ∧
    /- 5. Pareto(3/2) infinite-variance witness and explicit tail bound -/
    (IsProbabilityMeasure paretoMeasure ∧
      (∀ x : ℝ, 1 ≤ x → paretoMeasure {ω | x < ω} = ENNReal.ofReal (x ^ (-(3 / 2 : ℝ)))) ∧
      Integrable (fun ω : ℝ => ω) paretoMeasure ∧
      (∫ ω : ℝ, ω ∂paretoMeasure) = 3 ∧
      ¬ Integrable (fun ω : ℝ => ω ^ 2) paretoMeasure ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ),
        (∀ i, Measurable (X i)) →
        iIndepFun X P →
        (∀ i, P.map (X i) = paretoMeasure) →
        ∀ M x : ℝ, 1 ≤ M → 2 * M ^ (-(1 / 2 : ℝ)) < x →
          P {ω | x ≤ |(∑ i, X i ω) / n - 3|} ≤
            ENNReal.ofReal ((n : ℝ) * M ^ (-(3 / 2 : ℝ)) +
              (4 * M ^ (1 / 2 : ℝ) - 3) /
                ((n : ℝ) * (x - 2 * M ^ (-(1 / 2 : ℝ))) ^ 2))) := by
  sorry

end OMA.S_mo_149397_c2
