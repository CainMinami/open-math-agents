import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → (EuclidNumbers.Euclid n).Composite →
    ∃ m : ℕ, n < m ∧ (EuclidNumbers.Euclid m).Composite

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → (EuclidNumbers.Euclid n).Composite →
    ∃ m : ℕ, n < m ∧ (EuclidNumbers.Euclid m).Composite

theorem main : H1 → H2 → OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1_H2_R1
