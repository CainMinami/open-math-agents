import OMAStatements.S_arxiv_2308_04015_c2

-- Reduction arxiv-2308.04015-c2.R1 of Integration on complex Grassmannians, deformed monotone Hurwitz numbers, and interlacing phenomena
-- Credit: @adavidzh

namespace OMA.R_arxiv_2308_04015_c2_R1
open OMA.S_arxiv_2308_04015_c2
open scoped BigOperators
open Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (g n : ℕ) (μ : Fin n → ℕ), g % 2 = 0 → 1 ≤ n → (∀ i, 1 ≤ μ i) →
    ∀ σ : Equiv.Perm (Fin (edgeCount μ)), allCycleLengths σ = faceLengths μ →
      RealRooted (hurwitz g μ σ) ∧ RealRooted (dessin g μ σ) ∧
      ∀ (i : Fin n) (τ : Equiv.Perm (Fin (edgeCount (inc μ i)))),
        allCycleLengths τ = faceLengths (inc μ i) →
        Interlaces (hurwitz g μ σ) (hurwitz g (inc μ i) τ) ∧
        Interlaces (dessin g μ σ) (dessin g (inc μ i) τ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (g n : ℕ) (μ : Fin n → ℕ), g % 2 ≠ 0 → 1 ≤ n → (∀ i, 1 ≤ μ i) →
    ∀ σ : Equiv.Perm (Fin (edgeCount μ)), allCycleLengths σ = faceLengths μ →
      RealRooted (hurwitz g μ σ) ∧ RealRooted (dessin g μ σ) ∧
      ∀ (i : Fin n) (τ : Equiv.Perm (Fin (edgeCount (inc μ i)))),
        allCycleLengths τ = faceLengths (inc μ i) →
        Interlaces (hurwitz g μ σ) (hurwitz g (inc μ i) τ) ∧
        Interlaces (dessin g μ σ) (dessin g (inc μ i) τ)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2308_04015_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro g n μ
  by_cases hc : g % 2 = 0
  · exact @h1 g n μ hc
  · exact @h2 g n μ hc

end OMA.R_arxiv_2308_04015_c2_R1
