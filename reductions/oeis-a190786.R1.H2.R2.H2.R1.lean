import OMAReductions.R_oeis_a190786_R1_H2_R2
import Mathlib

/-!
# `σ(n)` modulo `4` for an odd square `n`

Step `oeis-a190786.R1.H2.R2.H2` asks that `σ(n) ≠ 3m` where `2m = n + 1` and all exponents of `n`
are even. Then `n = s²` is an odd square, so `n ≡ 1 (mod 8)`, `m ≡ 1 (mod 4)` and equality forces
`σ(n) ≡ 3 (mod 4)`. On the other hand `σ(s²) ≡ ∏ (2 v_r(s) + 1) = ∏ (v_r(n) + 1) (mod 4)`, the
product over the prime factors `r ≡ 1 (mod 4)` of `n` (`σ(r^(2e))` is `≡ 2e + 1` for `r ≡ 1` and
`≡ 1` for `r ≡ 3` modulo `4`). When this product is not `≡ 3 (mod 4)` there is no solution; this
case is settled here (`H1`, theorem `mod_four`). The other case remains as `H2`.
-/

namespace OMA.R_oeis_a190786_R1_H2_R2_H2_R1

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

/-- The case `∏ (v_r(n) + 1) ≢ 3 (mod 4)`, over the prime factors `r ≡ 1 (mod 4)` of `n`. -/
def H1 : Prop :=
  ∀ m n p : ℕ, Odd m → 2*m=n+1 → (∀ q, Even (n.factorization q)) →
    ¬ IsPrimePow n → p ∈ n.primeFactors → p%12=1 → n.factorization p%36=14 →
    (∀ q ∈ n.primeFactors, q%3=1 → 3 ∣ n.factorization q+1 → q=p) →
    (∏ r ∈ n.primeFactors.filter (fun r => r % 4 = 1), (n.factorization r + 1)) % 4 ≠ 3 → sigma 1 n ≠ 3*m

/-- The case `∏ (v_r(n) + 1) ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ m n p : ℕ, Odd m → 2*m=n+1 → (∀ q, Even (n.factorization q)) →
    ¬ IsPrimePow n → p ∈ n.primeFactors → p%12=1 → n.factorization p%36=14 →
    (∀ q ∈ n.primeFactors, q%3=1 → 3 ∣ n.factorization q+1 → q=p) →
    (∏ r ∈ n.primeFactors.filter (fun r => r % 4 = 1), (n.factorization r + 1)) % 4 = 3 → sigma 1 n ≠ 3*m

theorem mod_four : H1 := by
  intro m n p _ h2m he _ _ _ _ _ hprod heq
  have hn0 : n ≠ 0 := by omega
  obtain ⟨s, rfl⟩ := OMA.R_oeis_a190786_R1_H2_R2.square_of_even_support hn0 he
  have hs : Odd s :=
    (Nat.odd_iff.mpr (by omega : s ^ 2 % 2 = 1)).of_dvd_nat (dvd_pow_self s two_ne_zero)
  have h4 := sigma_sq_mod hs
  have hfac : (∏ r ∈ (s ^ 2).primeFactors.filter (fun r => r % 4 = 1),
      ((s ^ 2).factorization r + 1)) =
      ∏ r ∈ s.primeFactors.filter (fun r => r % 4 = 1), (2 * s.factorization r + 1) := by
    rw [Nat.primeFactors_pow s two_ne_zero, Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  rw [hfac] at hprod
  have h8 : s ^ 2 % 8 = 1 := by
    have h := Nat.odd_iff.mp hs
    have : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases this with h' | h' | h' | h' <;> rw [h']
  omega

theorem main : H1 → H2 → OMA.R_oeis_a190786_R1_H2_R2.H2 := by
  intro h1 h2 m n p hm h2m he hpp hp hp12 hv hu
  by_cases h : (∏ r ∈ n.primeFactors.filter (fun r => r % 4 = 1), (n.factorization r + 1)) % 4 = 3
  · exact h2 m n p hm h2m he hpp hp hp12 hv hu h
  · exact h1 m n p hm h2m he hpp hp hp12 hv hu h

end OMA.R_oeis_a190786_R1_H2_R2_H2_R1