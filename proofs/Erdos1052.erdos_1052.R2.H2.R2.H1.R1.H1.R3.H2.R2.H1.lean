import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R2.H1 := by
  intro c a S hc ha hS heq
  have h := Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p)
    (Nat.mem_primeFactors.2 ⟨Nat.prime_two, (dvd_pow_self 2 (by omega : a ≠ 0)).mul_right c,
      mul_ne_zero (by positivity) hc.pos.ne'⟩)
  rw [show (2 ^ a * c).factorization 2 = a by
    rw [Nat.factorization_mul (by positivity) hc.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat, add_zero], add_comm] at h
  refine (Nat.Coprime.pow_right (a + 1) (Nat.coprime_two_right.2
    (Nat.even_pow.2 ⟨even_two, by omega⟩).add_one)).dvd_of_dvd_mul_left ?_
  rw [show 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = 2 * (2 ^ a * c) * ∏ p ∈ S, p by ring, ← heq]
  exact h.mul_right _
