import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R2.H2

1. `2 ^ a + 1 ∣ n / 2 ^ a` and repeated-prime cross-divisibility follow from split balance.
2. For each `p` with `p + 1 ≠ 2 ^ (p + 1).factorization 2`, the odd part `ordCompl[2] (p + 1)`
   exceeds `1`, so its smallest prime factor `r` is an odd prime dividing `p + 1`.

Credit: @DPS0340
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro n hn ha S _ P hb
  have h0 := hn.2.ne'
  rw [← Nat.factorization_def n Nat.prime_two] at ha hb ⊢
  refine ⟨(Nat.Coprime.pow_right (n.factorization 2 + 1) (Nat.coprime_two_right.2
    (Nat.even_pow.2 ⟨even_two, by omega⟩).add_one)).dvd_of_dvd_mul_left ?_, fun q hq => ?_,
    fun p hp => ⟨((p + 1) / 2 ^ (p + 1).factorization 2).minFac, Nat.minFac_prime fun h =>
      (Finset.mem_filter.1 hp).2 (Nat.eq_of_dvd_of_div_eq_one (Nat.ordProj_dvd _ _) h).symm,
      fun h => Nat.not_dvd_ordCompl Nat.prime_two p.succ_ne_zero (h.symm.dvd.trans (Nat.minFac_dvd _)),
      (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd _ _)⟩⟩
  · rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2), ← prod_eq_two_mul hn,
      add_comm]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2
      ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization h0).2 (by omega), h0⟩)
  · have h := ((Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hq).mul_left
      (2 ^ (n.factorization 2 + 1))).mul_right (∏ p ∈ P, p)
    rw [← hb, ← Finset.mul_prod_erase S _ hq, mul_left_comm, mul_assoc] at h
    exact Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.coprime_add_self_right.2 (Nat.coprime_one_right _)) h
