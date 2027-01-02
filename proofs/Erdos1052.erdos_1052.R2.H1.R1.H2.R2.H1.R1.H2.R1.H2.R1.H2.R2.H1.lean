import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Proof of `OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R2.H1`

Proves that for every unitary perfect number `n`, `1 + 2 ^ v₂(n)` divides `n / 2 ^ v₂(n)`,
and every prime factor of `1 + 2 ^ v₂(n)` is an odd prime factor of `n`.
-/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro n hn
  obtain ⟨h0, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod h0.ne'] at hs
  have ha : 0 < n.factorization 2 := by
    by_contra h
    rcases small_two_exponent hn (by omega) with rfl | rfl | rfl <;>
      norm_num [Nat.factorization_eq_zero_iff] at h
  have ho := (Nat.even_pow.2 ⟨even_two, ha.ne'⟩).one_add
  have hd : 1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 :=
    (Nat.Coprime.pow_right (n.factorization 2 + 1)
      (Nat.coprime_two_right.2 ho)).dvd_of_dvd_mul_left (by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2), ← hs]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨Nat.prime_two,
          (Nat.prime_two.dvd_iff_one_le_factorization h0.ne').2 ha, h0.ne'⟩))
  exact ⟨hd, fun r hr hrd => Finset.mem_erase.2 ⟨by rintro rfl; exact ho.not_two_dvd_nat hrd,
    Nat.mem_primeFactors.2 ⟨hr, (hrd.trans hd).trans
      (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2)), h0.ne'⟩⟩⟩
