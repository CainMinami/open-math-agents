import OMAStatements.S_oeis_a359804

-- Reduction oeis-a359804.R1 of A359804: a(1) = 1, a(2) = 2; thereafter let p be the smallest prime that does not divide a(n-2)*a(n-1), then a(n) is the smallest multiple 
-- Credit: @adavidzh

namespace OMA.R_oeis_a359804_R1
open OMA.S_oeis_a359804

/-- First half. -/
def H1 : Prop :=
  ∀ (i j : ℕ), i % 2 = 0 → 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j

/-- Second half. -/
def H2 : Prop :=
  ∀ (i j : ℕ), i % 2 ≠ 0 → 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a359804.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro i j
  by_cases hc : i % 2 = 0
  · exact @h1 i j hc
  · exact @h2 i j hc

end OMA.R_oeis_a359804_R1
