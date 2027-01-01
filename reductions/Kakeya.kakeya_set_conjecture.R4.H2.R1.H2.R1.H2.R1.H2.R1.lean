import OMAReductions.R_Kakeya_kakeya_set_conjecture_R4_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 608.
-/

namespace OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1_H2_R1_H2_R1_H2_R1

open MeasureTheory Filter Metric
open scoped ENNReal

def H1 : Prop :=
  ∀ n : ℕ, 304 < n → n ≤ 608 → ∀ η : ℝ, 0 < η → ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet A → ENNReal.ofReal (δ ^ n) < volume A →
      volume A < ENNReal.ofReal (δ ^ ((n : ℝ) * η)) →
      (∫⁻ ω, (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (n - 1)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤
        ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) *
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ^
            (1 - 1 / (n : ℝ))

def H2 : Prop :=
  ∀ n : ℕ, 608 < n → ∀ η : ℝ, 0 < η → ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet A → ENNReal.ofReal (δ ^ n) < volume A →
      volume A < ENNReal.ofReal (δ ^ ((n : ℝ) * η)) →
      (∫⁻ ω, (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (n - 1)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤
        ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) *
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ^
            (1 - 1 / (n : ℝ))

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 608
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1_H2_R1_H2_R1_H2_R1
