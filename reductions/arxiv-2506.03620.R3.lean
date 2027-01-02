import OMAStatements.S_arxiv_2506_03620

-- Reduction arxiv-2506.03620.R3 of Primes of the form $ax+by$
-- Credit: @adavidzh

namespace OMA.R_arxiv_2506_03620_R3
open OMA.S_arxiv_2506_03620

/-- First half. -/
def H1 : Prop :=
  ∀ (a b : ℕ), a % 2 = 0 → 3 ≤ a → a < b → Nat.Coprime a b →
      (13 / 66 : ℝ) * (Nat.primeCounting (a * b - a - b) : ℝ) ≤ (piAB a b : ℝ) ∧
        (piAB a b : ℝ) ≤ (1 / 2 : ℝ) * (Nat.primeCounting (a * b - a - b) : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (a b : ℕ), a % 2 ≠ 0 → 3 ≤ a → a < b → Nat.Coprime a b →
      (13 / 66 : ℝ) * (Nat.primeCounting (a * b - a - b) : ℝ) ≤ (piAB a b : ℝ) ∧
        (piAB a b : ℝ) ≤ (1 / 2 : ℝ) * (Nat.primeCounting (a * b - a - b) : ℝ)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2506_03620.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a b
  by_cases hc : a % 2 = 0
  · exact @h1 a b hc
  · exact @h2 a b hc

end OMA.R_arxiv_2506_03620_R3
