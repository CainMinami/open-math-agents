import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1
import Mathlib



open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1.H1 := by
  intro n hn
  have h0 := hn.2
  have d : 2 ^ (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
      (1 + if p ^ n.factorization p % 4 = 3 then 1 else 0)) ∣ 2 * n := by
    rw [← prod_pow_eq_pow_sum, ← OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn]
    refine (prod_dvd_prod_of_dvd _ _ fun p hp => ?_).trans
      (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
    obtain ⟨hp, h2⟩ := mem_filter.1 hp
    have := Nat.odd_iff.1 (((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two h2).pow
      (n := n.factorization p))
    split_ifs <;> norm_num <;> omega
  have e : n.primeFactors.filter (fun p => p ^ n.factorization p % 4 = 3) =
      (n.primeFactors.filter (fun p => p ≠ 2)).filter (fun p => p ^ n.factorization p % 4 = 3) := by
    rw [filter_filter]
    refine filter_congr fun p hp => ⟨fun h => ⟨?_, h⟩, And.right⟩
    rintro rfl
    have := dvd_pow_self 2 (Nat.prime_two.factorization_pos_of_dvd h0.ne'
      (Nat.dvd_of_mem_primeFactors hp)).ne'
    omega
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (by omega), sum_add_distrib, sum_boole,
    Nat.factorization_mul two_ne_zero h0.ne', Finsupp.add_apply, Nat.prime_two.factorization_self] at d
  simp only [sum_const, smul_eq_mul, mul_one, Nat.cast_id] at d
  rw [e]
  omega
