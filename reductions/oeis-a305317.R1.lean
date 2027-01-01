import OMAStatements.S_oeis_a305317

-- Reduction oeis-a305317.R1 of A305317: a(n) gives the length of the period of the regular continued fraction of the quadratic irrational of any Markoff form representati
-- Credit: @adavidzh

namespace OMA.R_oeis_a305317_R1
open OMA.S_oeis_a305317

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → IsMarkoffNumber m →
      ∃! p : ℕ × ℕ, p.1 ≤ p.2 ∧ p.2 ≤ m ∧ IsMarkoffTriple p.1 p.2 m

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → IsMarkoffNumber m →
      ∃! p : ℕ × ℕ, p.1 ≤ p.2 ∧ p.2 ≤ m ∧ IsMarkoffTriple p.1 p.2 m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a305317.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a305317_R1
