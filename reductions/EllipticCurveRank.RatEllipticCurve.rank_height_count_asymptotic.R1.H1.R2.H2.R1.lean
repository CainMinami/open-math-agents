import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H1_R2

-- Reduction EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R1.H1.R2.H2.R1 of step EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R1.H1.R2.H2
-- Credit: @adavidzh


namespace OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H1_R2_H2_R1

open Filter EllipticCurveRank EllipticCurveRank.RatEllipticCurve
open OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H1_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (δ : ℝ), δ < 0 → 0 < δ → ∀ᶠ S : ℝ in atTop, ∀ U : Finset ℤ,
    (∀ a ∈ U, S^5 < |(a : ℝ)| ∧ |(a : ℝ)| ≤ S^40 ∧
      ∃ b : ℤ, 4 * a^3 + 27 * b^2 ≠ 0 ∧ |4 * (a : ℝ)^3 + 27 * (b : ℝ)^2| ≤ S^6) →
    (U.card : ℝ) ≤ S^5 * S^δ

/-- Second half. -/
def H2 : Prop :=
  ∀ (δ : ℝ), ¬ (δ < 0) → 0 < δ → ∀ᶠ S : ℝ in atTop, ∀ U : Finset ℤ,
    (∀ a ∈ U, S^5 < |(a : ℝ)| ∧ |(a : ℝ)| ≤ S^40 ∧
      ∃ b : ℤ, 4 * a^3 + 27 * b^2 ≠ 0 ∧ |4 * (a : ℝ)^3 + 27 * (b : ℝ)^2| ≤ S^6) →
    (U.card : ℝ) ≤ S^5 * S^δ

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H1_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro δ
  by_cases hc : δ < 0
  · exact @h1 δ hc
  · exact @h2 δ hc

end OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H1_R2_H2_R1
