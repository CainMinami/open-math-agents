import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R2
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark
-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R2.H2: the 2-adic
-- valuation of the unitary divisor sum.  Each odd prime factor p of n
-- contributes an even factor 1 + p ^ (n.factorization p), so the number
-- of odd prime factors is at most v2 (2 * n) = n.factorization 2 + 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R2.H2 := by
  intro n hn h
  have hval : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2
      = n.factorization 2 + 1 := by
    rw [h, Nat.factorization_mul (by norm_num) hn.ne']
    simp only [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]
    omega
  have hle : (n.primeFactors.erase 2).card
      ≤ (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
    calc (n.primeFactors.erase 2).card
        = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Finset.mem_erase] at hp
          have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp.2
          have hodd : Odd p := hprime.odd_of_ne_two hp.1
          have hdvd : 2 ∣ 1 + p ^ n.factorization p := by
            obtain ⟨k, hk⟩ := hodd.pow
            rw [hk]; exact ⟨k + 1, by ring⟩
          exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by positivity) hdvd
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 2 _)
            (fun p _ _ => Nat.zero_le _)
  omega
