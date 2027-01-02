import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3
import Mathlib

-- Credit: adapts Adam Carter, card_odd_primeFactors_le (reductions/Erdos1052.erdos_1052.R1.lean)


open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3.H1 := by
  intro n hn h4
  have ha : 5 ≤ n.factorization 2 := by
    by_contra h
    obtain rfl | rfl | rfl := small_two_exponent hn (by omega) <;>
      have := h4.trans (Finset.card_filter_le _ _) <;> revert this <;> decide +kernel
  have ⟨h0, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod h0.ne'] at hs
  have o : Odd (2 ^ n.factorization 2 + 1) := (Nat.even_pow.2 ⟨even_two, by omega⟩).add_one
  have d : 2 ^ n.factorization 2 + 1 ∣ n := by
    refine (Nat.coprime_two_right.2 o).dvd_of_dvd_mul_left ?_
    rw [← hs, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p)
      (Nat.support_factorization n ▸ Finsupp.mem_support_iff.2 (by omega))
  have := Nat.pow_le_pow_right two_pos ha
  exact ⟨by omega, ((Nat.coprime_two_right.2 o).pow_right (n.factorization 2)).dvd_of_dvd_mul_left
    (by rwa [Nat.ordProj_mul_ordCompl_eq_self]), by omega⟩
