import OMAReductions.R_oeis_a067874_R1_H1_R1_H2_R1

/-!
Split the band (300, 600] by what is known about the factorization of `primorial p - 1`.
H1 covers the 45 primes `p` of the band for which a complete factorization is known.
H2 and H3 are the two remaining primes, 541 and 563, where `primorial p - 1` has a composite cofactor
of 213 and 211 digits with no published factorization.
-/

namespace OMA.R_oeis_a067874_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p q : ℕ, 300 < p → p ≤ 600 → p ≠ 541 → p ≠ 563 → p.Prime → q.Prime →
    ¬ q * q ∣ primorial p - 1

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 541 < q → ¬ q * q ∣ primorial 541 - 1

def H3 : Prop :=
  ∀ q : ℕ, q.Prime → 563 < q → ¬ q * q ∣ primorial 563 - 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a067874_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 p q hlo hhi hp _ hq hpq
  by_cases ha : p = 541
  · subst ha
    exact h2 q hq hpq
  · by_cases hb : p = 563
    · subst hb
      exact h3 q hq hpq
    · exact h1 p q hlo hhi ha hb hp hq

end OMA.R_oeis_a067874_R1_H1_R1_H2_R1_H1_R1
