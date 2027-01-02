import OMAReductions.R_mo_235576_R1_H1_R2
import Mathlib

/-!
# `σ(b²)` modulo `4`

Source: https://mathoverflow.net/questions/235576

Step `mo-235576.R1.H1.R2.H1` asks that `2 σ(b²) + 1 ≠ 3 b²` for odd squarefree `b` that is not a
prime power (with a local square condition). As `b² ≡ 1 (mod 8)`, equality forces
`σ(b²) ≡ 1 (mod 4)`. On the other hand `σ(b²) = ∏ σ(p^(2 v_p(b)))`, and
`σ(p^(2e)) = 1 + p + ⋯ + p^(2e)` is `≡ 2e + 1 (mod 4)` for `p ≡ 1 (mod 4)` and `≡ 1 (mod 4)`
for `p ≡ 3 (mod 4)`. So `σ(b²) ≡ ∏ (2 v_p(b) + 1) (mod 4)`, the product over the prime factors
`p ≡ 1 (mod 4)` of `b`. When this product is `≡ 3 (mod 4)` there is no solution; this case is
settled here (`H1`, theorem `mod_four`). The other case remains as `H2`.
-/

namespace OMA.R_mo_235576_R1_H1_R2_H1_R1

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

private lemma sigma_sq_mod {b : ℕ} (hs : Odd b) :
    sigma 1 (b ^ 2) % 4 = (∏ p ∈ b.primeFactors.filter (fun p => p % 4 = 1),
      (2 * b.factorization p + 1)) % 4 := by
  have hs0 : b ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hs)
  have hσ : sigma 1 (b ^ 2) = ∏ p ∈ b.primeFactors, sigma 1 (p ^ (2 * b.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hs0),
      Nat.factorization_pow, Finsupp.prod_of_support_subset _
        (Finsupp.support_smul.trans (Nat.support_factorization b).subset) _
        (fun i _ => by rw [pow_zero]; exact isMultiplicative_sigma.map_one)]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  have hmod : ∀ p ∈ b.primeFactors, sigma 1 (p ^ (2 * b.factorization p)) % 4 =
      if p % 4 = 1 then (2 * b.factorization p + 1) % 4 else 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hs (Nat.dvd_of_mem_primeFactors hp))
    rw [sigma_one_apply_prime_pow hpp]
    split_ifs with h
    · exact gs4 h _
    · exact gs3 (by omega) _
  rw [hσ, Finset.prod_nat_mod, Finset.prod_congr rfl hmod, Finset.prod_ite,
    Finset.prod_const_one, mul_one, ← Finset.prod_nat_mod]

/-- The case `∏ (2 v_p(b) + 1) ≡ 3 (mod 4)`, over the prime factors `p ≡ 1 (mod 4)` of `b`. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → ¬ IsPrimePow b → Squarefree b →
    (∀ u v : ℕ, u * v = b → u.Coprime v →
      ∀ d : ℕ, d ∣ sigma 1 (u ^ 2) → ∃ x : ℕ, d ∣ x ^ 2 - 3 ∧ 3 ≤ x ^ 2) →
    (∏ p ∈ b.primeFactors.filter (fun p => p % 4 = 1), (2 * b.factorization p + 1)) % 4 = 3 →
    2 * sigma 1 (b ^ 2) + 1 ≠ 3 * b ^ 2

/-- The case `∏ (2 v_p(b) + 1) ≢ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → ¬ IsPrimePow b → Squarefree b →
    (∀ u v : ℕ, u * v = b → u.Coprime v →
      ∀ d : ℕ, d ∣ sigma 1 (u ^ 2) → ∃ x : ℕ, d ∣ x ^ 2 - 3 ∧ 3 ≤ x ^ 2) →
    (∏ p ∈ b.primeFactors.filter (fun p => p % 4 = 1), (2 * b.factorization p + 1)) % 4 ≠ 3 →
    2 * sigma 1 (b ^ 2) + 1 ≠ 3 * b ^ 2

theorem mod_four : H1 := by
  intro b hb _ _ _ _ hprod heq
  have h4 := sigma_sq_mod hb
  rw [hprod] at h4
  have h8 : b ^ 2 % 8 = 1 := by
    have h := Nat.odd_iff.mp hb
    have : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases this with h' | h' | h' | h' <;> rw [h']
  omega

theorem main : H1 → H2 → OMA.R_mo_235576_R1_H1_R2.H1 := by
  intro h1 h2 b hb hb1 hpp hsq hloc
  by_cases h : (∏ p ∈ b.primeFactors.filter (fun p => p % 4 = 1), (2 * b.factorization p + 1)) % 4 = 3
  · exact h1 b hb hb1 hpp hsq hloc h
  · exact h2 b hb hb1 hpp hsq hloc h

end OMA.R_mo_235576_R1_H1_R2_H1_R1