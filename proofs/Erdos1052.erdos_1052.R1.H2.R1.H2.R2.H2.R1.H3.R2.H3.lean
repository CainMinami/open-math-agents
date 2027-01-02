-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R1.H3.R2.H3
-- Credit: @filandra (clone of merged proof of Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R3.H1.R3.H2)
-- Shorter proof of the same statement (the earlier body was the clone named in the Credit line).

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1_H3_R2
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R3.H1.R3.H2 | PR 94923 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1_H3_R2.H3 := by
  intro P e
  refine (Nat.prime_three.pow_dvd_iff_le_factorization
    (Finset.prod_ne_zero_iff.2 fun p _ => by positivity)).1 ?_
  rw [← Finset.prod_const]
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
    (Nat.dvd_of_mod_eq_zero (by have := (Finset.mem_filter.1 hp).2.1; omega : (1 + p) % 3 = 0)).trans
      (by simpa using (Finset.mem_filter.1 hp).2.2.nat_add_dvd_pow_add_pow 1 p)).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
