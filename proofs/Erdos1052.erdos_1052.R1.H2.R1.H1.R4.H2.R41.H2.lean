import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R41
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R5.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R5
-- Credit: @Hankyone
--
-- The smallest odd prime factor p of a unitary perfect number n, when it divides n exactly
-- once, is a Mersenne prime: p + 1 is a power of 2.  Proof: p + 1 is one of the factors of the
-- product formula prod (1 + q) = 2 n, so it divides 2 n.  If p + 1 were not a power of 2 it
-- would have an odd prime factor r; then r divides n, so r >= p by minimality, while
-- p + 1 = r k with k >= 2 (k = 1 would make r = p + 1 even), so 2 r <= p + 1: a contradiction.
--
-- The product formula used here is the lemma prod_eq_two_mul of the merged reduction
-- reductions/Erdos1052.erdos_1052.R1.lean (by @adammcarter), which this file's reduction imports.

open OMA.R_Erdos1052_erdos_1052_R1
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R41.H2 := by
  intro n p hn hpS hp2 hsmall he
  have hpn : p + 1 ∣ 2 * n := by
    rw [← (sum_udiv_of_isUnitaryPerfect hn).2, sum_udiv_eq_prod hn.2.ne']
    simpa [he, add_comm] using Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hpS
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) fun {q} hq hqd => ?_⟩
  by_contra hq2
  have h1 := hsmall q (Nat.mem_primeFactors.2 ⟨hq, ((Nat.coprime_primes hq Nat.prime_two).2
    hq2).dvd_of_dvd_mul_left (hqd.trans hpn), hn.2.ne'⟩) hq2
  have h2 := Nat.le_of_dvd (by omega) (((Nat.coprime_primes Nat.prime_two hq).2
    (Ne.symm hq2)).mul_dvd_of_dvd_of_dvd
    ((Nat.prime_of_mem_primeFactors hpS).odd_of_ne_two hp2).add_one.two_dvd hqd)
  have := hq.two_le
  omega
