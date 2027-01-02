import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H2_R1_H2_R1

open scoped BigOperators

/-- Each qualifying simple prime contributes a positive summand to the q-valuation of the balance product. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H2_R1_H2_R1.H3 := by
  intro n q hn hq
  refine (hq.pow_dvd_iff_le_factorization (by have := hn.2; omega)).1 ?_
  rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn, ← Finset.prod_const]
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
    simpa [(Finset.mem_filter.1 hp).2.1] using (Finset.mem_filter.1 hp).2.2).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
