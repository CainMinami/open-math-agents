import OMAStatements.S_oeis_a072924_c2

-- Reduction oeis-a072924-c2.R1 of A072924: Least k such that floor((1+1/k)^n) is prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a072924_c2_R1
open OMA.S_oeis_a072924_c2

/-- First half. -/
def H1 : Prop :=
  ∃ (k : ℕ), k % 2 = 0 ∧ 2 ≤ k ∧
      Set.Infinite { n : ℕ | Nat.Prime (Nat.floor ((1 + 1 / (k : ℚ)) ^ n)) }

/-- Second half. -/
def H2 : Prop :=
  ∃ (k : ℕ), k % 2 ≠ 0 ∧ 2 ≤ k ∧
      Set.Infinite { n : ℕ | Nat.Prime (Nat.floor ((1 + 1 / (k : ℚ)) ^ n)) }

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a072924_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨k, _hc, hrest⟩
  exact ⟨k, hrest⟩

end OMA.R_oeis_a072924_c2_R1
