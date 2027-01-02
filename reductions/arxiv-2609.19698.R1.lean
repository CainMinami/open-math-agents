import OMAStatements.S_arxiv_2609_19698

-- Reduction arxiv-2609.19698.R1 of Determination of the potential by a fixed angle scattering data
-- Credit: @adavidzh

namespace OMA.R_arxiv_2609_19698_R1
open OMA.S_arxiv_2609_19698
open Laplacian

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ∀ V₁ V₂ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) V₁ → HasCompactSupport V₁ →
    ContDiff ℝ (⊤ : ℕ∞) V₂ → HasCompactSupport V₂ →
    (∀ k : ℝ, 0 < k → ∀ (u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℂ)
      (A : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ),
      IsScatteredWave V₁ k ω u₁ → IsFarField k u₁ A →
      IsScatteredWave V₂ k ω u₂ → IsFarField k u₂ A) →
    V₁ = V₂

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ∀ V₁ V₂ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) V₁ → HasCompactSupport V₁ →
    ContDiff ℝ (⊤ : ℕ∞) V₂ → HasCompactSupport V₂ →
    (∀ k : ℝ, 0 < k → ∀ (u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℂ)
      (A : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ),
      IsScatteredWave V₁ k ω u₁ → IsFarField k u₁ A →
      IsScatteredWave V₂ k ω u₂ → IsFarField k u₂ A) →
    V₁ = V₂

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2609_19698.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_arxiv_2609_19698_R1
