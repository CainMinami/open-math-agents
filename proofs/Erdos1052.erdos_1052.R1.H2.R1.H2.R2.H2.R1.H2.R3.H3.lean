import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R1.H2.R3.H3
-- Credit: @quenzburn

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1_H2_R3.H3 := by
  intro n hn h
  have D := (Finset.prod_dvd_prod_of_dvd (fun _ => 2) (fun p => 1 + p ^ n.factorization p)
    fun p hp => even_iff_two_dvd.1 (odd_one.add_odd ((Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase hp)).odd_of_ne_two (Finset.ne_of_mem_erase hp)).pow)).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (n.primeFactors.erase_subset 2))
  rw [Finset.prod_const, h] at D
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 D
  rw [Nat.factorization_mul two_ne_zero hn.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at this
  omega
