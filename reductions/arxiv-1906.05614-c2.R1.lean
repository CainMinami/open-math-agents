import OMAStatements.S_arxiv_1906_05614_c2

-- Reduction arxiv-1906.05614-c2.R1 of An Asymmetric Random Rado Theorem: 1-statement
-- Credit: @adavidzh

namespace OMA.R_arxiv_1906_05614_c2_R1
open OMA.S_arxiv_1906_05614_c2
open scoped BigOperators
open Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (r : ℕ) (rows cols : Fin (r + 2) → ℕ) (A : ∀ i : Fin (r + 2), Matrix (Fin (rows i)) (Fin (cols i)) ℤ), r % 2 = 0 → (∀ i, IsRadoMatrix (A i)) →
    (∀ i j, i ≤ j → density (A j) ≤ density (A i)) →
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ p : ℕ → Set.Icc (0 : ℝ) 1,
        let exponent := -(asymmetricDensity (A 0) (A 1))⁻¹
        let prob := fun n : ℕ => radoProbability A n (p n).val
        ((∀ᶠ (n : ℕ) in atTop, C * (n : ℝ) ^ exponent ≤ (p n).val) →
          Tendsto prob atTop (nhds 1)) ∧
        ((∀ᶠ (n : ℕ) in atTop, (p n).val ≤ c * (n : ℝ) ^ exponent) →
          Tendsto prob atTop (nhds 0))

/-- Second half. -/
def H2 : Prop :=
  ∀ (r : ℕ) (rows cols : Fin (r + 2) → ℕ) (A : ∀ i : Fin (r + 2), Matrix (Fin (rows i)) (Fin (cols i)) ℤ), r % 2 ≠ 0 → (∀ i, IsRadoMatrix (A i)) →
    (∀ i j, i ≤ j → density (A j) ≤ density (A i)) →
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ p : ℕ → Set.Icc (0 : ℝ) 1,
        let exponent := -(asymmetricDensity (A 0) (A 1))⁻¹
        let prob := fun n : ℕ => radoProbability A n (p n).val
        ((∀ᶠ (n : ℕ) in atTop, C * (n : ℝ) ^ exponent ≤ (p n).val) →
          Tendsto prob atTop (nhds 1)) ∧
        ((∀ᶠ (n : ℕ) in atTop, (p n).val ≤ c * (n : ℝ) ^ exponent) →
          Tendsto prob atTop (nhds 0))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1906_05614_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r rows cols A
  by_cases hc : r % 2 = 0
  · exact @h1 r rows cols A hc
  · exact @h2 r rows cols A hc

end OMA.R_arxiv_1906_05614_c2_R1
