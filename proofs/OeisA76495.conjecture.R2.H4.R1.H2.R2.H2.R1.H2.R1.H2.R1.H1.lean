import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

open ArithmeticFunction Finset

private lemma sq_dvd {n p : ℕ} (hn0 : n ≠ 0) (hodd : Odd (sigma 1 n))
    (hm : p ∈ n.primeFactors) (hp2 : p ≠ 2) : p ^ 2 ∣ n := by
  have hp := Nat.prime_of_mem_primeFactors hm
  rw [sigma_one_apply, Nat.sum_divisors hn0] at hodd
  have h := hodd.of_dvd_nat (dvd_prod_of_mem (fun p => ∑ k ∈ range (n.factorization p + 1), p ^ k) hm)
  rw [hp.pow_dvd_iff_le_factorization hn0]
  by_contra
  have : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hm
  rw [show n.factorization p = 1 by omega] at h
  simp [sum_range_succ, parity_simps] at h
  exact Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two hp2) h

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ hcard hodd h4 _ _ hv
  have hn0 : n ≠ 0 := by omega
  have h2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp (show 2 ^ 2 ∣ n from h4)
  have h8 : 2 ^ 3 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr (by
    obtain ⟨k, hk⟩ := hv
    omega)
  have h2m : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans (by decide) h4, hn0⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp
    (show 1 < (n.primeFactors.erase 2).card by rw [card_erase_of_mem h2m]; omega)
  rw [mem_erase] at hp hq
  have pp := Nat.prime_of_mem_primeFactors hp.2
  have qp := Nat.prime_of_mem_primeFactors hq.2
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two hp.1)
  have qo := Nat.odd_iff.mp (qp.odd_of_ne_two hq.1)
  have hdvd : 2 ^ 3 * p ^ 2 * q ^ 2 ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (.mul_left (.pow _ _ ((Nat.coprime_primes Nat.prime_two qp).mpr hq.1.symm))
        (.pow _ _ ((Nat.coprime_primes pp qp).mpr hpq)))
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (.pow _ _ ((Nat.coprime_primes Nat.prime_two pp).mpr hp.1.symm)) h8
        (sq_dvd hn0 hodd hp.2 hp.1))
      (sq_dvd hn0 hodd hq.2 hq.1)
  have := Nat.le_of_dvd (by omega) hdvd
  have := pp.two_le
  have := qp.two_le
  have : 15 ≤ p * q := by
    rcases hpq.lt_or_gt with h | h
    · exact Nat.mul_le_mul (show 3 ≤ p by omega) (show 5 ≤ q by omega)
    · exact Nat.mul_le_mul (show 5 ≤ p by omega) (show 3 ≤ q by omega)
  nlinarith
