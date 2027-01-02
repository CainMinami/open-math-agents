import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2_H2_R1

/-!
Refine H2 at n = 608.
-/

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2_H2_R1_H2_R1

open Set Metric MeasureTheory Filter Topology

def H1 : Prop :=
  ∀ n : ℕ, 304 < n → n ≤ 608 → ∀ (p : ℕ) [Fact p.Prime] (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
    ∀ [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (μ : Measure ℤ_[p]),
      IsProbabilityMeasure μ → μ.IsAddHaarMeasure →
    ∀ g : ℤ_[p] → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn (Function.uncurry g) (univ ×ˢ closedBall c r) →
      (∀ x ∈ closedBall c r, g 0 x = x) →
      (∀ x ∈ closedBall c r, ∀ a b, g a (g b x) = g (a + b) x) →
      (∀ x ∈ closedBall c r, ∀ a, dist (g a x) x ≤ r / 8) →
      ∀ i : Fin n, interior ((fun x => ((∫ a, g a x ∂μ), x i)) '' closedBall c r) = ∅

def H2 : Prop :=
  ∀ n : ℕ, 608 < n → ∀ (p : ℕ) [Fact p.Prime] (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
    ∀ [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (μ : Measure ℤ_[p]),
      IsProbabilityMeasure μ → μ.IsAddHaarMeasure →
    ∀ g : ℤ_[p] → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn (Function.uncurry g) (univ ×ˢ closedBall c r) →
      (∀ x ∈ closedBall c r, g 0 x = x) →
      (∀ x ∈ closedBall c r, ∀ a b, g a (g b x) = g (a + b) x) →
      (∀ x ∈ closedBall c r, ∀ a, dist (g a x) x ≤ r / 8) →
      ∀ i : Fin n, interior ((fun x => ((∫ a, g a x ∂μ), x i)) '' closedBall c r) = ∅

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 608
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2_H2_R1_H2_R1
