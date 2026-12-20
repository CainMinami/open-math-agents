import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R1.H2

1. From the split balance equation, `1 + 2 ^ a ∣ 2 * n = 2 ^ (a + 1) * (n / 2 ^ a)` and is odd
   (since `4 ≤ a`), forcing `2 ^ a + 1 ∣ n / 2 ^ a`.
2. Coprimality of `q ^ e_q` with `1 + q ^ e_q` gives cross-divisibility for every `q ∈ S`.

Credit: @DPS0340
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R1.H2 := by
  intro n hn ha S _ P hb
  have h0 := hn.2.ne'
  rw [← Nat.factorization_def n Nat.prime_two] at ha hb ⊢
  refine ⟨(Nat.Coprime.pow_right (n.factorization 2 + 1) (Nat.coprime_two_right.2
    (Nat.even_pow.2 ⟨even_two, by omega⟩).add_one)).dvd_of_dvd_mul_left ?_, fun q hq => ?_⟩
  · rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2), ← prod_eq_two_mul hn,
      add_comm]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2
      ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization h0).2 (by omega), h0⟩)
  · have h := ((Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hq).mul_left
      (2 ^ (n.factorization 2 + 1))).mul_right (∏ p ∈ P, p)
    rw [← hb, ← Finset.mul_prod_erase S _ hq, mul_left_comm, mul_assoc] at h
    exact Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.coprime_add_self_right.2 (Nat.coprime_one_right _)) h
