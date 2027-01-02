import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R2_H2_R1.H3 := by
  intro d e c B S hS hd hB h8
  rw [← Finset.prod_filter_mul_prod_filter_not S (· ∣ d), ← mul_assoc, mul_assoc (2 ^ e)] at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.1 (Nat.Coprime.dvd_of_dvd_mul_right
    (Nat.Coprime.prod_right fun r hr => ((hS r (Finset.mem_filter.1 hr).1).coprime_iff_not_dvd.2
      (Finset.mem_filter.1 hr).2).symm) hd)
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ha
  rw [mul_assoc]
  refine mul_dvd_mul (pow_dvd_pow 2 (by
    by_contra h
    exact h8 (Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega : 3 ≤ i)) _)) : 2 ^ i ∣ 2 ^ 2)
    (hb.trans (mul_dvd_mul_left c ?_))
  rw [← Finset.prod_Ico_id_eq_factorial]
  exact Finset.prod_dvd_prod_of_subset _ _ _ fun r hr => Finset.mem_Ico.2
    ⟨(hS r (Finset.mem_filter.1 hr).1).pos, Nat.lt_succ_of_le (hB r (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 hr).2)⟩
