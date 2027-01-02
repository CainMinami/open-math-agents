import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R3

-- Shorter proof of the same statement: 3 divides 1 + p, and 1 + p divides 1 + p ^ e for odd e
-- (Odd.nat_add_dvd_pow_add_pow). The earlier body was a copy of the proof credited below, filed by @eltociear.

-- Shorter proof. Credit: @mhismail3, porting the merged proof of the identical statement
-- Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H2.

open Finset


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R3.H2 := by
  intro P e
  rw [Nat.factorization_prod fun p _ => by positivity, Finsupp.finsetSum_apply, Finset.card_filter]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs with h
  · exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).1
      ((by omega : 3 ∣ 1 + p).trans (by simpa using h.2.nat_add_dvd_pow_add_pow 1 p))
  · exact Nat.zero_le _
