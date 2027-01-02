import OMAStatements.S_oeis_a022885

-- Reduction oeis-a022885.R1 of A022885: Primes p=prime(k) such that prime(k) + prime(k+3) = prime(k+1) + prime(k+2).
-- Credit: @adavidzh

namespace OMA.R_oeis_a022885_R1
open OMA.S_oeis_a022885

/-- First half. -/
def H1 : Prop :=
  ∀ (q : ℚ), Nonempty (ℚ) → q ≠ 1 →
      Filter.Eventually (fun N : ℕ => countRatio N q < countRatio N 1) Filter.atTop

/-- Second half. -/
def H2 : Prop :=
  ∀ (q : ℚ), ¬ Nonempty (ℚ) → q ≠ 1 →
      Filter.Eventually (fun N : ℕ => countRatio N q < countRatio N 1) Filter.atTop

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a022885.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro q
  by_cases hc : Nonempty (ℚ)
  · exact @h1 q hc
  · exact @h2 q hc

end OMA.R_oeis_a022885_R1
