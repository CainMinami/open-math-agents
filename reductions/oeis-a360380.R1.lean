import OMAStatements.S_oeis_a360380

-- Reduction oeis-a360380.R1 of A360380: a(n) = number of the diagonal of the Wythoff array, A035513, that includes prime(n). See Comments.
-- Credit: @adavidzh

namespace OMA.R_oeis_a360380_R1
open OMA.S_oeis_a360380

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℤ), d < 0 → {p : ℕ | p.Prime ∧ ∃ r c : ℕ,
      0 < r ∧ (c : ℤ) + 1 - r = d ∧ entry r c = p}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℤ), ¬ (d < 0) → {p : ℕ | p.Prime ∧ ∃ r c : ℕ,
      0 < r ∧ (c : ℤ) + 1 - r = d ∧ entry r c = p}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a360380.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d < 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_oeis_a360380_R1
