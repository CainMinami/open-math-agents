import OMAStatements.S_oeis_a241947_c2

-- Reduction oeis-a241947-c2.R1 of A241947: Numbers n for which A241927(n) = 2.
-- Credit: @adavidzh

namespace OMA.R_oeis_a241947_c2_R1
open OMA.S_oeis_a241947_c2

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ n : ℕ, N < n → ¬ IsA241947 n

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ n : ℕ, N < n → ¬ IsA241947 n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a241947_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_oeis_a241947_c2_R1
