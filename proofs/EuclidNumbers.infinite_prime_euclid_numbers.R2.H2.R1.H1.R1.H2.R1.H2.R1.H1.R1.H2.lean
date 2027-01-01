import OMAReductions.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Step EuclidNumbers.infinite_prime_euclid_numbers.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction EuclidNumbers.infinite_prime_euclid_numbers.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1
-- Credit: @romanturtle3126
-- H2 := ∀ (t : ℕ), t % 2 ≠ 0 → 7 < t → t ≤ 8 → ∃ N : ℕ, t ≤     ((range N).filter fun n => Euclid n < (Euclid n).minFac ^ 3).card

theorem OMA.solution : OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2
  intro t ht h7 h8
  exfalso
  omega

