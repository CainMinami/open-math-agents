import OMAReductions.R_oeis_a008848_R1_H3_R1
import Mathlib

/-!
# `σ(b²)` modulo `4`

Step `oeis-a008848.R1.H3.R1.H1` asks that `σ(b²)` is not a square when `σ(a²) = b²` (for even
composite `a`). Since `σ(n²)` is always odd, `b` is odd. Then `σ(b²) = ∏ σ(p^(2 v_p(b)))`, and
`σ(p^(2e))` is `≡ 2e + 1 (mod 4)` for `p ≡ 1 (mod 4)` and `≡ 1 (mod 4)` for `p ≡ 3 (mod 4)`, so
`σ(b²) ≡ ∏ (2 v_p(b) + 1) (mod 4)`, the product over the prime factors `p ≡ 1 (mod 4)` of `b`.
When this product is `≡ 3 (mod 4)`, `σ(b²)` is not a square; this case is settled here (`H1`,
theorem `mod_four`). The other case remains as `H2`.
-/

namespace OMA.R_oeis_a008848_R1_H3_R1_H1_R1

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

private lemma sigma_sq_mod {b : ℕ} (hb : Odd b) :
    sigma 1 (b ^ 2) % 4 = (∏ p ∈ b.primeFactors.filter (fun p => p % 4 = 1),
      (2 * b.factorization p + 1)) % 4 := by
  have hb0 : b ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hb)
  have hσ : sigma 1 (b ^ 2) = ∏ p ∈ b.primeFactors, sigma 1 (p ^ (2 * b.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hb0),
      Nat.factorization_pow, Finsupp.prod_of_support_subset _
        (Finsupp.support_smul.trans (Nat.support_factorization b).subset) _
        (fun i _ => by rw [pow_zero]; exact isMultiplicative_sigma.map_one)]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  have hmod : ∀ p ∈ b.primeFactors, sigma 1 (p ^ (2 * b.factorization p)) % 4 =
      if p % 4 = 1 then (2 * b.factorization p + 1) % 4 else 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hb (Nat.dvd_of_mem_primeFactors hp))
    rw [sigma_one_apply_prime_pow hpp]
    split_ifs with h
    · exact gs4 h _
    · exact gs3 (by omega) _
  rw [hσ, Finset.prod_nat_mod, Finset.prod_congr rfl hmod, Finset.prod_ite,
    Finset.prod_const_one, mul_one, ← Finset.prod_nat_mod]


private lemma gs2 (r : ℕ) : (∑ i ∈ Finset.range (r + 1), 2 ^ i) % 2 = 1 := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod]
    simp

private lemma gso {p : ℕ} (hp : p % 2 = 1) (r : ℕ) :
    (∑ i ∈ Finset.range r, p ^ i) % 2 = r % 2 := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    exact (Nat.add_mod k 1 2).symm

private lemma sigma_sq_odd {a : ℕ} (ha0 : a ≠ 0) : sigma 1 (a ^ 2) % 2 = 1 := by
  have hσ : sigma 1 (a ^ 2) = ∏ p ∈ a.primeFactors, sigma 1 (p ^ (2 * a.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 ha0),
      Nat.factorization_pow, Finsupp.prod_of_support_subset _
        (Finsupp.support_smul.trans (Nat.support_factorization a).subset) _
        (fun i _ => by rw [pow_zero]; exact isMultiplicative_sigma.map_one)]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  have hmod : ∀ p ∈ a.primeFactors, sigma 1 (p ^ (2 * a.factorization p)) % 2 = 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_apply_prime_pow hpp]
    rcases hpp.eq_two_or_odd with h | h
    · subst h; exact gs2 _
    · rw [gso h]; omega
  rw [hσ, Finset.prod_nat_mod, Finset.prod_congr rfl hmod, Finset.prod_const_one]
  norm_num

/-- The case `∏ (2 v_p(b) + 1) ≡ 3 (mod 4)`, over the prime factors `p ≡ 1 (mod 4)` of `b`. -/
def H1 : Prop := ∀ a b : ℕ, (2 ≤ a ∧ a < b ∧ ¬ a.Prime ∧ ¬ b.Prime ∧ sigma 1 (a ^ 2) = b ^ 2) → Even a →
  (∏ p ∈ b.primeFactors.filter (fun p => p % 4 = 1), (2 * b.factorization p + 1)) % 4 = 3 → ¬ IsSquare (sigma 1 (b ^ 2))

/-- The case `∏ (2 v_p(b) + 1) ≢ 3 (mod 4)`. -/
def H2 : Prop := ∀ a b : ℕ, (2 ≤ a ∧ a < b ∧ ¬ a.Prime ∧ ¬ b.Prime ∧ sigma 1 (a ^ 2) = b ^ 2) → Even a →
  (∏ p ∈ b.primeFactors.filter (fun p => p % 4 = 1), (2 * b.factorization p + 1)) % 4 ≠ 3 → ¬ IsSquare (sigma 1 (b ^ 2))

theorem mod_four : H1 := by
  intro a b ⟨ha2, _, _, _, heq⟩ _ hprod ⟨y, hy⟩
  have h2 := sigma_sq_odd (show a ≠ 0 by omega)
  rw [heq] at h2
  have hb : Odd b := (Nat.odd_iff.mpr h2).of_dvd_nat (dvd_pow_self b two_ne_zero)
  have h4 := sigma_sq_mod hb
  rw [hprod, hy] at h4
  have : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rw [Nat.mul_mod] at h4
  rcases this with h' | h' | h' | h' <;> rw [h'] at h4 <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a008848_R1_H3_R1.H1 := by
  intro h1 h2 a b hc he
  by_cases h : (∏ p ∈ b.primeFactors.filter (fun p => p % 4 = 1), (2 * b.factorization p + 1)) % 4 = 3
  · exact h1 a b hc he h
  · exact h2 a b hc he h

end OMA.R_oeis_a008848_R1_H3_R1_H1_R1