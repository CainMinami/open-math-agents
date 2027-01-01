import OMAReductions.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a246914.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a246914.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @damred

theorem OMA.solution : OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p k _ hi _ _ _ _ _ many
  have lower : 2^28 ≤ 2*p+1 := calc
    2^28 ≤ (2 : ℕ)^(2*p+1).primeFactors.card :=
      Nat.pow_le_pow_right (by decide) many
    _ = ∏ _q ∈ (2*p+1).primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
    _ ≤ ∏ q ∈ (2*p+1).primeFactors, q :=
      Finset.prod_le_prod' fun _ h => (Nat.prime_of_mem_primeFactors h).two_le
    _ ≤ 2*p+1 := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
  omega
