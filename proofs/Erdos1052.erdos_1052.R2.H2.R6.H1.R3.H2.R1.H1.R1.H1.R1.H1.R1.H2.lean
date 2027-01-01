import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Step H2 (75 < c <= 150) of the block argument.

An odd number c in (75, 150] in which every prime appears with exponent at
least two is 81, 121 or 125: every other odd number in the range has a prime
divisor whose square does not divide it.  The hypothesis 3 | prod (1 + p^v) removes 81 (1 + 3^4 = 82)
and 121 (1 + 11^2 = 122), leaving c = 125.

For c = 125 the left side of the product identity carries 1 + 5^3 = 126, which
is divisible by 9.  The right side 2 * (2^a * 125) * prod_S p has no factor 3
in 2 * (2^a * 125) and at most one in prod_S p (the elements of S are distinct
primes, so the prime 3 occurs at most once).  Hence the identity has no
solution and t = 0, N = 0 work.
-/

namespace AuxE1052

private lemma odd_powerful (c : ℕ) (hc1 : 75 < c) (hc2 : c ≤ 150) (hodd : Odd c)
    (hpow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) :
    c = 81 ∨ c = 121 ∨ c = 125 := by
  have hc0 : c ≠ 0 := by omega
  have key : ∀ p : ℕ, p.Prime → p ∣ c → p * p ∣ c := by
    intro p hp hd
    have h1 := hpow p (Nat.mem_primeFactors.mpr ⟨hp, hd, hc0⟩)
    have h2 := (hp.pow_dvd_iff_le_factorization hc0).mpr h1
    rwa [sq] at h2
  have hmod : c % 2 = 1 := Nat.odd_iff.mp hodd
  have k3 : c % 3 = 0 → c % 9 = 0 := by
    intro h
    have h' := key 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h)
    omega
  have k5 : c % 5 = 0 → c % 25 = 0 := by
    intro h
    have h' := key 5 (by norm_num) (Nat.dvd_of_mod_eq_zero h)
    omega
  have k7 : c % 7 = 0 → c % 49 = 0 := by
    intro h
    have h' := key 7 (by norm_num) (Nat.dvd_of_mod_eq_zero h)
    omega
  have k11 : c % 11 = 0 → c % 121 = 0 := by
    intro h
    have h' := key 11 (by norm_num) (Nat.dvd_of_mod_eq_zero h)
    omega
  have k13 : c % 13 = 0 → c % 169 = 0 := by
    intro h
    have h' := key 13 (by norm_num) (Nat.dvd_of_mod_eq_zero h)
    omega
  clear hpow hodd hc0
  interval_cases c
  all_goals first
    | omega
    | exact absurd (Nat.le_of_dvd (by norm_num) (key _ (by norm_num) dvd_rfl)) (by norm_num)

private lemma pf_of_pow (q e : ℕ) (hq : q.Prime) (he : e ≠ 0) :
    (q ^ e).primeFactors = {q} := by
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hd, -⟩
    exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  · rintro rfl
    refine ⟨hq, ?_, pow_ne_zero e hq.ne_zero⟩
    obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
    exact ⟨p ^ e', by rw [Nat.succ_eq_add_one, pow_succ']⟩

private lemma three_filter (c : ℕ) (hc : c = 81 ∨ c = 121 ∨ c = 125)
    (h3 : 3 ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) : c = 125 := by
  rcases hc with h | h | h
  · exfalso
    rw [h] at h3
    have hpf : (81 : ℕ).primeFactors = {3} := by
      rw [show (81 : ℕ) = 3 ^ 4 by norm_num]; exact pf_of_pow 3 4 (by decide) (by norm_num)
    have hfac : (81 : ℕ).factorization 3 = 4 := by
      rw [show (81 : ℕ) = 3 ^ 4 by norm_num]
      exact Nat.factorization_pow_self (by decide : Nat.Prime 3)
    rw [hpf, Finset.prod_singleton, hfac] at h3
    exact absurd h3 (by norm_num)
  · exfalso
    rw [h] at h3
    have hpf : (121 : ℕ).primeFactors = {11} := by
      rw [show (121 : ℕ) = 11 ^ 2 by norm_num]; exact pf_of_pow 11 2 (by decide) (by norm_num)
    have hfac : (121 : ℕ).factorization 11 = 2 := by
      rw [show (121 : ℕ) = 11 ^ 2 by norm_num]
      exact Nat.factorization_pow_self (by decide : Nat.Prime 11)
    rw [hpf, Finset.prod_singleton, hfac] at h3
    exact absurd h3 (by norm_num)
  · exact h

end AuxE1052

open AuxE1052 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro c hc1 hc2 hodd hpow h3 hdense r hr
  have hc125 : c = 125 := three_filter c (odd_powerful c hc1 hc2 hodd hpow) h3
  subst hc125
  refine ⟨0, 0, fun a S h5 hcard hS heq _ => ?_⟩
  exfalso
  have hpf5 : (125 : ℕ).primeFactors = {5} := by
    rw [show (125 : ℕ) = 5 ^ 3 by norm_num]; exact pf_of_pow 5 3 (by decide) (by norm_num)
  have hfac5 : (125 : ℕ).factorization 5 = 3 := by
    rw [show (125 : ℕ) = 5 ^ 3 by norm_num]
    exact Nat.factorization_pow_self (by decide : Nat.Prime 5)
  have hprod : ∏ q ∈ (125 : ℕ).primeFactors, (1 + q ^ (125 : ℕ).factorization q) = 126 := by
    rw [hpf5, Finset.prod_singleton, hfac5]
    norm_num
  rw [hprod] at heq
  -- the left side is divisible by 9
  have h9L : 9 ∣ ((2 ^ a + 1) * 126) * ∏ p ∈ S, (1 + p) := by
    refine ⟨(2 ^ a + 1) * 14 * ∏ p ∈ S, (1 + p), ?_⟩
    ring
  rw [heq] at h9L
  -- 3 is coprime to 2 * (2^a * 125)
  have h3A : ¬ (3 ∣ 2 * (2 ^ a * 125)) := by
    intro hd
    rcases (Nat.prime_three.dvd_mul).mp hd with h | h
    · norm_num at h
    · rcases (Nat.prime_three.dvd_mul).mp h with h2 | h2
      · exact absurd (Nat.prime_three.dvd_of_dvd_pow h2) (by norm_num)
      · have h5 : 3 ∣ 5 ^ 3 := by rw [show (125 : ℕ) = 5 ^ 3 by norm_num] at h2; exact h2
        exact absurd (Nat.prime_three.dvd_of_dvd_pow h5) (by norm_num)
  have hcop : Nat.Coprime 9 (2 * (2 ^ a * 125)) := by
    have hc3 : Nat.Coprime 3 (2 * (2 ^ a * 125)) :=
      Nat.prime_three.coprime_iff_not_dvd.mpr h3A
    have h := hc3.pow_left 2
    simpa using h
  have h9P : 9 ∣ ∏ p ∈ S, p := hcop.dvd_of_dvd_mul_left h9L
  have h3P : 3 ∣ ∏ p ∈ S, p := dvd_trans (by norm_num : 3 ∣ 9) h9P
  have hpp : Prime 3 := Nat.prime_iff.mp Nat.prime_three
  obtain ⟨p, hpS, hp3⟩ := (Prime.dvd_finsetProd_iff hpp (fun x => x)).mp h3P
  have hpprime : p.Prime := (hS p hpS).1
  have hp3eq : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpprime).mp hp3
  subst p
  have hPeq : ∏ q ∈ S, q = 3 * ∏ q ∈ S.erase 3, q := by
    have h := Finset.mul_prod_erase S (fun x => x) hpS
    simpa using h.symm
  rw [hPeq] at h9P
  have h3Pe : 3 ∣ ∏ q ∈ S.erase 3, q := by
    have h := h9P
    rw [show (9 : ℕ) = 3 * 3 by norm_num] at h
    exact (Nat.mul_dvd_mul_iff_left (by decide : (0 : ℕ) < 3)).mp h
  obtain ⟨q, hqS, h3q⟩ := (Prime.dvd_finsetProd_iff hpp (fun x => x)).mp h3Pe
  have hqS' : q ∈ S := Finset.mem_of_mem_erase hqS
  have hqne : q ≠ 3 := (Finset.mem_erase.mp hqS).1
  have hqeq : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS q hqS').1).mp h3q).symm
  exact hqne hqeq
