import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H3_R3.H3 := by
  rintro _ h p k hp rfl
  have := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  rcases k.eq_zero_or_pos with rfl | hk
  · simp at this
  · rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton, hp.factorization_pow,
      Finsupp.single_eq_same] at this
    have := Nat.one_lt_pow hk.ne' hp.one_lt
    omega
