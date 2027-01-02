import OMAReductions.R_mse_468037_R1_H2_R2
import Mathlib

/-!
# Euler form modulo `4`

Source: https://math.stackexchange.com/questions/468037

Step `mse-468037.R1.H2.R2.H2` asks that an odd `N = q^k m²` in Euler form (a prime `q ≡ 1 (mod 4)`, `k ≡ 1 (mod 4)`) is not perfect.
Write `k + 1 = 2j` and `q + 1 = 2r` (`j`, `r` odd). Pairing the terms of `σ(q^k)`, each pair is
`≡ 1 + q (mod 8)`, so `σ(q^k) = 2t` with `t ≡ jr (mod 4)` odd. Perfection gives
`t σ(m²) = q^k m² ≡ 1 (mod 4)`, hence `σ(m²) ≡ jr (mod 4)`. On the other hand
`σ(m²) ≡ ∏ (2 v_p(m) + 1) (mod 4)`, the product over the prime factors `p ≡ 1 (mod 4)` of `m`. When
this product is not `≡ jr (mod 4)` there is no such perfect number; this case is settled here
(`H1`, theorem `mod_four`). The other case remains as `H2`.
-/

namespace OMA.R_mse_468037_R1_H2_R2_H2_R1

open ArithmeticFunction

private lemma gs4 {p : ℕ} (hp : p % 4 = 1) (r : ℕ) :
    (∑ i ∈ Finset.range r, p ^ i) % 4 = r % 4 := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    exact (Nat.add_mod k 1 4).symm

private lemma pmod {p : ℕ} (hp : p % 4 = 3) (k : ℕ) :
    p ^ (2 * k) % 4 = 1 ∧ p ^ (2 * k + 1) % 4 = 3 := by
  have h2 : (p ^ 2) % 4 = 1 := by rw [Nat.pow_mod, hp]
  have e1 : p ^ (2 * k) % 4 = 1 := by rw [pow_mul, Nat.pow_mod, h2, one_pow]; norm_num
  refine ⟨e1, ?_⟩
  rw [pow_succ, Nat.mul_mod, e1, hp]

private lemma gs3 {p : ℕ} (hp : p % 4 = 3) (e : ℕ) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 4 = 1 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have a := (pmod hp k).2
    have b : p ^ (2 * k + 2) % 4 = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by ring]
      exact (pmod hp (k + 1)).1
    omega

private lemma sigma_sq_mod {s : ℕ} (hs : Odd s) :
    sigma 1 (s ^ 2) % 4 = (∏ p ∈ s.primeFactors.filter (fun p => p % 4 = 1),
      (2 * s.factorization p + 1)) % 4 := by
  have hs0 : s ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hs)
  have hσ : sigma 1 (s ^ 2) = ∏ p ∈ s.primeFactors, sigma 1 (p ^ (2 * s.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hs0),
      Nat.factorization_pow, Finsupp.prod_of_support_subset _
        (Finsupp.support_smul.trans (Nat.support_factorization s).subset) _
        (fun i _ => by rw [pow_zero]; exact isMultiplicative_sigma.map_one)]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  have hmod : ∀ p ∈ s.primeFactors, sigma 1 (p ^ (2 * s.factorization p)) % 4 =
      if p % 4 = 1 then (2 * s.factorization p + 1) % 4 else 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hs (Nat.dvd_of_mem_primeFactors hp))
    rw [sigma_one_apply_prime_pow hpp]
    split_ifs with h
    · exact gs4 h _
    · exact gs3 (by omega) _
  rw [hσ, Finset.prod_nat_mod, Finset.prod_congr rfl hmod, Finset.prod_ite,
    Finset.prod_const_one, mul_one, ← Finset.prod_nat_mod]

private lemma psq {p : ℕ} (hp : p % 2 = 1) : p ^ 2 % 8 = 1 := by
  have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases this with h' | h' | h' | h' <;> rw [h']

private lemma spair {p r : ℕ} (hp : p % 2 = 1) (hr : p + 1 = 2 * r) (j : ℕ) :
    (∑ i ∈ Finset.range (2 * j), p ^ i) % 8 = (2 * (j * r)) % 8 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have a : p ^ (2 * j) % 8 = 1 := by rw [pow_mul, Nat.pow_mod, psq hp]; norm_num
    have b : p ^ (2 * j + 1) % 8 = p % 8 := by rw [pow_succ, Nat.mul_mod, a, one_mul, Nat.mod_mod]
    rw [show (j + 1) * r = j * r + r by ring]
    omega

/-- For an odd perfect number `p^e m²` in Euler form, `σ(m²)` is pinned modulo `4`. -/
private lemma euler_key {p e m : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (he : e % 4 = 1)
    (hm : Odd m) (heq : sigma 1 (p ^ e) * sigma 1 (m ^ 2) = 2 * (p ^ e * m ^ 2)) :
    sigma 1 (m ^ 2) % 4 = ((e + 1) / 2 * ((p + 1) / 2)) % 4 := by
  obtain ⟨j, hj⟩ : ∃ j, e + 1 = 2 * j := ⟨(e + 1) / 2, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, p + 1 = 2 * r := ⟨(p + 1) / 2, by omega⟩
  have hA : sigma 1 (p ^ e) % 8 = (2 * (j * r)) % 8 := by
    rw [sigma_one_apply_prime_pow hp, hj]
    exact spair (by omega) hr j
  obtain ⟨t, ht⟩ : ∃ t, sigma 1 (p ^ e) = 2 * t := ⟨sigma 1 (p ^ e) / 2, by omega⟩
  have ht4 : t % 4 = (j * r) % 4 := by omega
  rw [ht, mul_assoc] at heq
  have hts : t * sigma 1 (m ^ 2) = p ^ e * m ^ 2 := Nat.eq_of_mul_eq_mul_left (by norm_num) heq
  have hP : p ^ e % 4 = 1 := by rw [Nat.pow_mod, hp4]; norm_num
  have hQ : m ^ 2 % 4 = 1 := by
    have h := Nat.odd_iff.mp hm
    have : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rw [Nat.pow_mod]
    rcases this with h' | h' <;> rw [h']
  have h4 : (t % 4) * (sigma 1 (m ^ 2) % 4) % 4 = 1 := by
    rw [← Nat.mul_mod, hts, Nat.mul_mod, hP, hQ]
  have hjr : (j * r) % 2 = 1 := by
    have hj2 : j % 2 = 1 := by omega
    have hr2 : r % 2 = 1 := by omega
    rw [Nat.mul_mod, hj2, hr2]
  have htc : t % 4 = 1 ∨ t % 4 = 3 := by omega
  have hsc : sigma 1 (m ^ 2) % 4 = 0 ∨ sigma 1 (m ^ 2) % 4 = 1 ∨ sigma 1 (m ^ 2) % 4 = 2 ∨
      sigma 1 (m ^ 2) % 4 = 3 := by omega
  rw [show (e + 1) / 2 = j by omega, show (p + 1) / 2 = r by omega]
  rcases htc with h1 | h1 <;> rcases hsc with h2 | h2 | h2 | h2 <;> rw [h1, h2] at h4 <;> omega
/-- The case `∏ (2 v_p(m) + 1) ≢ ((k + 1)/2) ((q + 1)/2) (mod 4)`. -/
def H1 : Prop := ∀ N q k m : ℕ, Odd N → q.Prime → q%4=1 → k%4=1 → q.Coprime m →
  q≠101 → N=q^k*m^2 → 101^2∣N →
  ((∃ a ∈ N.primeFactors, ∃ b ∈ N.primeFactors, a≠b ∧
      101∣sigma 1 (a^N.factorization a) ∧ 101∣sigma 1 (b^N.factorization b)) ∨
   ∃ r ∈ N.primeFactors, 101^2∣sigma 1 (r^N.factorization r) ∧
      (101∣N.factorization r+1 ∨ 181≤r ∧ r^100%10201=1)) →
  (∏ q ∈ m.primeFactors.filter (fun q => q % 4 = 1), (2 * m.factorization q + 1)) % 4 ≠ ((k + 1) / 2 * ((q + 1) / 2)) % 4 → ¬N.Perfect

/-- The case `∏ (2 v_p(m) + 1) ≡ ((k + 1)/2) ((q + 1)/2) (mod 4)`. -/
def H2 : Prop := ∀ N q k m : ℕ, Odd N → q.Prime → q%4=1 → k%4=1 → q.Coprime m →
  q≠101 → N=q^k*m^2 → 101^2∣N →
  ((∃ a ∈ N.primeFactors, ∃ b ∈ N.primeFactors, a≠b ∧
      101∣sigma 1 (a^N.factorization a) ∧ 101∣sigma 1 (b^N.factorization b)) ∨
   ∃ r ∈ N.primeFactors, 101^2∣sigma 1 (r^N.factorization r) ∧
      (101∣N.factorization r+1 ∨ 181≤r ∧ r^100%10201=1)) →
  (∏ q ∈ m.primeFactors.filter (fun q => q % 4 = 1), (2 * m.factorization q + 1)) % 4 = ((k + 1) / 2 * ((q + 1) / 2)) % 4 → ¬N.Perfect

theorem mod_four : H1 := by
  intro N q k m hN hq hq4 hk hcop _ hNd _ _ hprod hperf
  subst hNd
  have hm : Odd m :=
    (hN.of_dvd_nat (dvd_mul_left (m ^ 2) _)).of_dvd_nat (dvd_pow_self m two_ne_zero)
  have hpos : 0 < q ^ k * m ^ 2 := Nat.pos_of_ne_zero (fun h => by rw [h] at hN; exact Nat.not_odd_zero hN)
  have heq := (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow k 2 hcop)] at heq
  have h1 := euler_key hq hq4 hk hm heq
  have h2 := sigma_sq_mod hm
  omega

theorem main : H1 → H2 → OMA.R_mse_468037_R1_H2_R2.H2 := by
  intro h1 h2 N q k m hN hq hq4 hk hcop hq101 hNd h101 hex
  by_cases h : (∏ q ∈ m.primeFactors.filter (fun q => q % 4 = 1), (2 * m.factorization q + 1)) % 4 = ((k + 1) / 2 * ((q + 1) / 2)) % 4
  · exact h2 N q k m hN hq hq4 hk hcop hq101 hNd h101 hex h
  · exact h1 N q k m hN hq hq4 hk hcop hq101 hNd h101 hex h

end OMA.R_mse_468037_R1_H2_R2_H2_R1