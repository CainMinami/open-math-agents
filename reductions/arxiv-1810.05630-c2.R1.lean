import OMAStatements.S_arxiv_1810_05630_c2

-- Reduction arxiv-1810.05630-c2.R1 of Strichartz estimates for the Schroedinger equation on non-rectangular two-dimensional tori
-- Credit: @adavidzh

namespace OMA.R_arxiv_1810_05630_c2_R1
open OMA.S_arxiv_1810_05630_c2
open MeasureTheory

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → 0 < d →
      ∀ᵐ a : Upper d → ℝ ∂volume, InRegion a → (symMatrix a).PosDef →
        ∀ p ε : ℝ, 2 ≤ p → 0 < ε →
          ∃ K : ℝ, 0 < K ∧
            ∀ N T : ℝ, 1 ≤ N → 1 ≤ T →
              ∀ f : (Fin d → ℤ) →₀ ℂ,
                (∀ k ∈ f.support, ∑ i, (k i : ℝ) ^ 2 ≤ N ^ 2) →
                (∫ t in Set.Icc 0 T, ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
                    ‖evolution a f t x‖ ^ p) ^ (1 / p) ≤
                  K * N ^ ε *
                    (N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) +
                      T ^ (1 / p) * ∑ n ∈ Finset.range (d + 1),
                        N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p)) *
                    Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 0 < d →
      ∀ᵐ a : Upper d → ℝ ∂volume, InRegion a → (symMatrix a).PosDef →
        ∀ p ε : ℝ, 2 ≤ p → 0 < ε →
          ∃ K : ℝ, 0 < K ∧
            ∀ N T : ℝ, 1 ≤ N → 1 ≤ T →
              ∀ f : (Fin d → ℤ) →₀ ℂ,
                (∀ k ∈ f.support, ∑ i, (k i : ℝ) ^ 2 ≤ N ^ 2) →
                (∫ t in Set.Icc 0 T, ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
                    ‖evolution a f t x‖ ^ p) ^ (1 / p) ≤
                  K * N ^ ε *
                    (N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) +
                      T ^ (1 / p) * ∑ n ∈ Finset.range (d + 1),
                        N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p)) *
                    Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1810_05630_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_arxiv_1810_05630_c2_R1
