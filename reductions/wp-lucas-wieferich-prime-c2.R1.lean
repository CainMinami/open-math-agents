import OMAStatements.S_wp_lucas_wieferich_prime_c2

-- Reduction wp-lucas-wieferich-prime-c2.R1 of Infinitely many Lucas–Wieferich primes for the pair (a, −1)?
-- Credit: @adavidzh

namespace OMA.R_wp_lucas_wieferich_prime_c2_R1
open OMA.S_wp_lucas_wieferich_prime_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℤ), a < 0 → 0 < a → {p : ℕ | IsLucasWieferichPrime a p}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℤ), ¬ (a < 0) → 0 < a → {p : ℕ | IsLucasWieferichPrime a p}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_lucas_wieferich_prime_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : a < 0
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_wp_lucas_wieferich_prime_c2_R1
