import OMAReductions.R_Mersenne_new_mersenne_conjecture_variants_prime_R2_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → Odd p → 23 < p →
    (((mersenne p).Prime ∧ Mersenne.Nat.GivesWagstaffPrime p) ∨
     ((mersenne p).Prime ∧ Mersenne.Nat.IsSpecialForm p) ∨
     (Mersenne.Nat.GivesWagstaffPrime p ∧ Mersenne.Nat.IsSpecialForm p)) →
    (mersenne p).Prime ∧ Mersenne.Nat.GivesWagstaffPrime p ∧ Mersenne.Nat.IsSpecialForm p

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → Odd p → 23 < p →
    (((mersenne p).Prime ∧ Mersenne.Nat.GivesWagstaffPrime p) ∨
     ((mersenne p).Prime ∧ Mersenne.Nat.IsSpecialForm p) ∨
     (Mersenne.Nat.GivesWagstaffPrime p ∧ Mersenne.Nat.IsSpecialForm p)) →
    (mersenne p).Prime ∧ Mersenne.Nat.GivesWagstaffPrime p ∧ Mersenne.Nat.IsSpecialForm p

theorem main : H1 → H2 → OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R2_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R2_H2_R1_H2_R1
