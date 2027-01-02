import OMAReductions.R_mo_342609_R1_H1_R2_H1_R1
import Mathlib

/-!
# `σ(u)` and `u + φ(u)` modulo `4`

Source: https://mathoverflow.net/questions/342609

Step `mo-342609.R1.H1.R2.H1.R1.H2` asks that `σ(u) ≠ u + φ(u)` for an odd square `u` with at
least three prime factors. Since `u` has two distinct odd prime factors, `4 ∣ φ(u)`, and
`u ≡ 1 (mod 8)`, so `u + φ(u) ≡ 1 (mod 4)`. On the other hand, writing `u = s²`,
`σ(u) ≡ ∏ (v_p(u) + 1) (mod 4)`, the product over the prime factors `p ≡ 1 (mod 4)` of `u`
(`σ(p^(2e))` is `≡ 2e + 1` for `p ≡ 1` and `≡ 1` for `p ≡ 3` modulo `4`). When this product is
not `≡ 1 (mod 4)` there is no solution; this case is settled here (`H1`, theorem `mod_four`).
The other case remains as `H2`.
-/

namespace OMA.R_mo_342609_R1_H1_R2_H1_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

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


private lemma four_dvd_totient {u : ℕ} (hu : Odd u) (hc : 2 ≤ u.primeFactors.card) :
    4 ∣ u.totient := by
  have hu0 : u ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hu
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < u.primeFactors.card by omega)
  obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (show 1 < u.primeFactors.card by omega) p
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqq := Nat.prime_of_mem_primeFactors hq
  have hp3 : 3 ≤ p := by
    have := hpp.two_le
    have := Nat.odd_iff.mp (hu.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    omega
  have hq3 : 3 ≤ q := by
    have := hqq.two_le
    have := Nat.odd_iff.mp (hu.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
    omega
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self u p
  have hcop : (p ^ u.factorization p).Coprime (u / p ^ u.factorization p) :=
    (Nat.coprime_ordCompl hpp hu0).pow_left _
  have he : 0 < u.factorization p := hpp.factorization_pos_of_dvd hu0 (Nat.dvd_of_mem_primeFactors hp)
  have hA : 2 < p ^ u.factorization p := lt_of_lt_of_le (by omega) (Nat.le_self_pow he.ne' p)
  have hqw : q ∣ u / p ^ u.factorization p := by
    have hqu : q ∣ p ^ u.factorization p * (u / p ^ u.factorization p) :=
      hsplit.symm ▸ Nat.dvd_of_mem_primeFactors hq
    have hqc : q.Coprime (p ^ u.factorization p) :=
      ((Nat.coprime_primes hqq hpp).mpr hqp).pow_right _
    exact hqc.dvd_of_dvd_mul_left hqu
  have hw0 : 0 < u / p ^ u.factorization p := Nat.ordCompl_pos p hu0
  have hB : 2 < u / p ^ u.factorization p := lt_of_lt_of_le (by omega) (Nat.le_of_dvd hw0 hqw)
  rw [← hsplit, Nat.totient_mul hcop]
  obtain ⟨x, hx⟩ := Nat.totient_even hA
  obtain ⟨y, hy⟩ := Nat.totient_even hB
  rw [hx, hy]
  exact ⟨x * y, by ring⟩

/-- The case `∏ (v_p(u) + 1) ≢ 1 (mod 4)`, over the prime factors `p ≡ 1 (mod 4)` of `u`. -/
def H1 : Prop :=
  ∀ u : ℕ, Odd u → IsSquare u → 3 ≤ u.primeFactors.card → ¬ 3 ∣ u →
    (∏ p ∈ u.primeFactors.filter (fun p => p % 4 = 1), (u.factorization p + 1)) % 4 ≠ 1 →
    sigma 1 u ≠ u + u.totient

/-- The case `∏ (v_p(u) + 1) ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ u : ℕ, Odd u → IsSquare u → 3 ≤ u.primeFactors.card → ¬ 3 ∣ u →
    (∏ p ∈ u.primeFactors.filter (fun p => p % 4 = 1), (u.factorization p + 1)) % 4 = 1 →
    sigma 1 u ≠ u + u.totient

theorem mod_four : H1 := by
  intro u hu hsq hc _ hprod heq
  have hphi := four_dvd_totient hu (by omega)
  obtain ⟨s, rfl⟩ := hsq
  have hs : Odd s := (Nat.odd_mul.mp hu).1
  have h4 := sigma_sq_mod hs
  have hfac : (∏ p ∈ (s * s).primeFactors.filter (fun p => p % 4 = 1),
      ((s * s).factorization p + 1)) =
      ∏ p ∈ s.primeFactors.filter (fun p => p % 4 = 1), (2 * s.factorization p + 1) := by
    rw [← sq, Nat.primeFactors_pow s two_ne_zero, Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  rw [hfac] at hprod
  rw [sq] at h4
  have hQ : s * s % 4 = 1 := by
    have h := Nat.odd_iff.mp hs
    have : s % 4 = 1 ∨ s % 4 = 3 := by omega
    rw [Nat.mul_mod]
    rcases this with h' | h' <;> rw [h']
  omega

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 u hu hsq hc h3
  by_cases h : (∏ p ∈ u.primeFactors.filter (fun p => p % 4 = 1), (u.factorization p + 1)) % 4 = 1
  · exact h2 u hu hsq hc h3 h
  · exact h1 u hu hsq hc h3 h

end OMA.R_mo_342609_R1_H1_R2_H1_R1_H2_R1