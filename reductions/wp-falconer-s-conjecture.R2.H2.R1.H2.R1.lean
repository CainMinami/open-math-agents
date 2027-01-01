import OMAReductions.R_wp_falconer_s_conjecture_R2_H2_R1

/-!
Refine H2 at d = 604.
-/

namespace OMA.R_wp_falconer_s_conjecture_R2_H2_R1_H2_R1

open MeasureTheory
open scoped ENNReal

def H1 : Prop :=
  ∀ d : ℕ, 302 < d → d ≤ 604 → ∀ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ →
    IsCompact μ.support → ∀ s C : ℝ, (d : ℝ) / 2 < s → 0 < C →
    (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 < t →
        μ (Metric.ball x t) ≤ ENNReal.ofReal (C * t ^ s)) →
    0 < volume {r : ℝ | ∃ x ∈ μ.support, ∃ y ∈ μ.support, dist x y = r}

def H2 : Prop :=
  ∀ d : ℕ, 604 < d → ∀ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ →
    IsCompact μ.support → ∀ s C : ℝ, (d : ℝ) / 2 < s → 0 < C →
    (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 < t →
        μ (Metric.ball x t) ≤ ENNReal.ofReal (C * t ^ s)) →
    0 < volume {r : ℝ | ∃ x ∈ μ.support, ∃ y ∈ μ.support, dist x y = r}

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 604
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_wp_falconer_s_conjecture_R2_H2_R1_H2_R1
