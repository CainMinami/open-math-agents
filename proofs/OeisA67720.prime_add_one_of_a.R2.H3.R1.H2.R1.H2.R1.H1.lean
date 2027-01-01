import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Finite exclusion for the step H1 of OeisA67720 R2.H3.R1.H2.R1.H2.R1

For even k with 300 < k <= 600 no prime p = 1 mod 4 with p^2 | k^2+1 can have
a prime q | k+1 with p | q-1 while k+1 has at least three distinct prime factors.
This is checked by the kernel on the 150 even k and the 52 primes 1 mod 4 up to 601.
(Necessarily p <= 600 from p^2 <= k^2+1, and q, being a prime factor of k+1, is
searched in the prime factor list of k+1.)  All remaining hypotheses of H1 are then
irrelevant.
-/

namespace Aux

def primes4mod1 : List ℕ :=
  [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197,
   229, 233, 241, 257, 269, 277, 281, 293, 313, 317, 337, 349, 353, 373, 389, 397, 401, 409, 421,
   433, 449, 457, 461, 509, 521, 541, 557, 569, 577, 593, 601]

theorem prime_mem_list :
    ∀ j : Fin 150, (4 * (j.val + 1) + 1).Prime → 4 * (j.val + 1) + 1 ∈ primes4mod1 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem check_even :
    ∀ kf : Fin 150, ∀ p ∈ primes4mod1,
      (decide (3 ≤ (2 * kf.val + 302 + 1).primeFactors.card) &&
       ((2 * kf.val + 302) ^ 2 + 1) % p ^ 2 == 0 &&
       (2 * kf.val + 302 + 1).primeFactorsList.any (fun q => (q - 1) % p == 0)) = false := by
  decide +kernel

end Aux

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro k p hk300 hk600 hk3 hkEven hphi hnp hωm hωk2 hp hpmod hp2dvd hpphi hpcot hq hs hdiv h64 hcot
  obtain ⟨q, hqp, hqm, hpm⟩ := hq
  have hpge5 : 5 ≤ p := by
    have hp2 := hp.two_le
    have hdm := Nat.div_add_mod p 4
    have hlt := Nat.mod_lt p (by decide : 0 < 4)
    omega
  have hple600 : p ≤ 600 := by
    have hd : p ^ 2 ≤ k ^ 2 + 1 := Nat.le_of_dvd (by positivity) hp2dvd
    have hksq : k ^ 2 ≤ 600 ^ 2 := Nat.pow_le_pow_left hk600 2
    by_contra hbig
    have h601 : 601 ≤ p := by omega
    have hsq : 601 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h601 2
    nlinarith
  obtain ⟨a, ha⟩ := hkEven
  have hk2a : k = 2 * a := by omega
  let kf : Fin 150 := ⟨a - 151, by omega⟩
  have hkf : 2 * kf.val + 302 = k := by dsimp [kf]; omega
  let jf : Fin 150 := ⟨p / 4 - 1, by omega⟩
  have hjf : 4 * (jf.val + 1) + 1 = p := by
    dsimp [jf]
    have hdm := Nat.div_add_mod p 4
    omega
  have hp_mem : p ∈ Aux.primes4mod1 := by
    rw [← hjf]
    exact Aux.prime_mem_list jf (by rw [hjf]; exact hp)
  have hm0 : k + 1 ≠ 0 := by omega
  have hqmem : q ∈ (k + 1).primeFactorsList :=
    (Nat.mem_primeFactorsList (n := k + 1) (p := q) hm0).mpr ⟨hqp, hqm⟩
  have hany : ((k + 1).primeFactorsList.any (fun q => (q - 1) % p == 0)) = true := by
    rw [List.any_eq_true]
    exact ⟨q, hqmem, by simp [Nat.mod_eq_zero_of_dvd hpm]⟩
  have hz : (k ^ 2 + 1) % p ^ 2 = 0 := Nat.mod_eq_zero_of_dvd hp2dvd
  have htrue :
      (decide (3 ≤ (k + 1).primeFactors.card) &&
       ((k ^ 2 + 1) % p ^ 2 == 0) &&
       ((k + 1).primeFactorsList.any (fun q => (q - 1) % p == 0))) = true := by
    simp [hωm, hz, hany]
  have hfalse := Aux.check_even kf p hp_mem
  simp only [hkf] at hfalse
  rw [htrue] at hfalse
  exact absurd hfalse (by decide)
