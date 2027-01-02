import OMAReductions.R_OeisA17666_conjecture_R1_H1_R2
import Mathlib

/-!
# `σ(m²)` modulo `4` against the special prime `q = s/d`

Step `OeisA17666.conjecture.R1.H1.R2.H2` concerns odd `m`, `s = σ(m²)`, `d = 2m² - s > 0` with
`d ∣ s`, and asks that `q = s/d` is not a prime `≡ 1 (mod 4)` coprime to `m`. If `q ≡ 1 (mod 4)`
then `u = (q + 1)/2` is odd and `d u = m² ≡ 1 (mod 4)`, so `d ≡ u (mod 4)` and `s = d q ≡ u (mod 4)`.
On the other hand `σ(m²) ≡ ∏ (2 v_p(m) + 1) (mod 4)`, the product over the prime factors
`p ≡ 1 (mod 4)` of `m`. When this product is not `≡ (q + 1)/2 (mod 4)` the special prime cannot
occur; this case is settled here (`H1`, theorem `mod_four`). The other case remains as `H2`.
-/

namespace OMA.R_OeisA17666_conjecture_R1_H1_R2_H2_R1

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

/-- The case `∏ (2 v_p(m) + 1) ≢ (s/d + 1)/2 (mod 4)`, over the prime factors `p ≡ 1 (mod 4)`
of `m`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m →
    let s := σ 1 (m ^ 2)
    let d := 2 * m ^ 2 - s
    0 < d → s % d = 0 →
    (∏ p ∈ m.primeFactors.filter (fun p => p % 4 = 1), (2 * m.factorization p + 1)) % 4 ≠ ((s / d + 1) / 2) % 4 →
    ¬ ((s / d).Prime ∧ (s / d) % 4 = 1 ∧ ¬ (s / d) ∣ m)

/-- The case `∏ (2 v_p(m) + 1) ≡ (s/d + 1)/2 (mod 4)`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m →
    let s := σ 1 (m ^ 2)
    let d := 2 * m ^ 2 - s
    0 < d → s % d = 0 →
    (∏ p ∈ m.primeFactors.filter (fun p => p % 4 = 1), (2 * m.factorization p + 1)) % 4 = ((s / d + 1) / 2) % 4 →
    ¬ ((s / d).Prime ∧ (s / d) % 4 = 1 ∧ ¬ (s / d) ∣ m)

theorem mod_four : H1 := by
  intro m hm s d hd hsd hprod ⟨_, hq4, _⟩
  have hs : s = σ 1 (m ^ 2) := rfl
  have hdv : d = 2 * m ^ 2 - s := rfl
  have hdq : d * (s / d) = s := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hsd)
  have h4 := sigma_sq_mod hm
  rw [← hs] at h4
  obtain ⟨q, hq⟩ : ∃ q, q = s / d := ⟨_, rfl⟩
  rw [← hq] at hdq hq4 hprod
  clear_value s d
  have hsd2 : s + d = 2 * m ^ 2 := by omega
  have h2u : 2 * ((q + 1) / 2) = q + 1 := by omega
  have hu : d * ((q + 1) / 2) = m ^ 2 := by
    have : 2 * (d * ((q + 1) / 2)) = 2 * m ^ 2 :=
      calc 2 * (d * ((q + 1) / 2)) = d * (2 * ((q + 1) / 2)) := by ring
        _ = d * q + d := by rw [h2u]; ring
        _ = 2 * m ^ 2 := by rw [hdq, hsd2]
    omega
  have hQ : m ^ 2 % 4 = 1 := by
    have h := Nat.odd_iff.mp hm
    have : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rw [Nat.pow_mod]
    rcases this with h' | h' <;> rw [h']
  have h1 : (d % 4) * (((q + 1) / 2) % 4) % 4 = 1 := by rw [← Nat.mul_mod, hu, hQ]
  have h2 : s % 4 = (d % 4) * (q % 4) % 4 := by rw [← hdq, Nat.mul_mod]
  rw [hq4] at h2
  have hdc : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  have huc : (q + 1) / 2 % 4 = 0 ∨ (q + 1) / 2 % 4 = 1 ∨ (q + 1) / 2 % 4 = 2 ∨
      (q + 1) / 2 % 4 = 3 := by omega
  rcases hdc with e1 | e1 | e1 | e1 <;> rcases huc with e2 | e2 | e2 | e2 <;>
    rw [e1, e2] at h1 <;> omega

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 m hm s d hd hsd
  by_cases h : (∏ p ∈ m.primeFactors.filter (fun p => p % 4 = 1), (2 * m.factorization p + 1)) % 4 = ((s / d + 1) / 2) % 4
  · exact h2 m hm hd hsd h
  · exact h1 m hm hd hsd h

end OMA.R_OeisA17666_conjecture_R1_H1_R2_H2_R1