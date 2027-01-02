import OMAReductions.R_oeis_a262766_R2
import Mathlib

-- Proof of oeis-a262766.R2.H1: if r = 0 or sum_{d|r} chi4(d) > 0, then r is a sum of two integer squares.
-- Contrapositive: by multiplicativity of chi4, any odd prime p = 3 (mod 4) dividing r to an odd power forces the signed divisor sum to vanish;
-- otherwise Fermat's two-square theorem (Nat.eq_sq_add_sq_iff) expresses r as x^2 + y^2.

namespace OMA.P_oeis_a262766_R2_H1

open scoped BigOperators

/-- The non-principal Dirichlet character modulo 4. -/
def chi4 (d : ℕ) : ℤ :=
  if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0

lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  simp only [chi4]
  have hm : (a * b) % 4 = (a % 4 * (b % 4)) % 4 := Nat.mul_mod a b 4
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    simp [hm, ha, hb]

/-- The divisor sum of chi4 is multiplicative on coprime arguments. -/
lemma sum_chi4_mul_of_coprime {a b : ℕ} (hcop : a.Coprime b) :
    (∑ d ∈ (a * b).divisors, chi4 d) =
      (∑ d ∈ a.divisors, chi4 d) * (∑ d ∈ b.divisors, chi4 d) := by
  calc ∑ d ∈ (a * b).divisors, chi4 d
      = ∑ x ∈ a.divisors ×ˢ b.divisors, chi4 (x.1 * x.2) := by
        rw [hcop.divisors_mul, Finset.sum_map]
        exact Finset.sum_attach (a.divisors ×ˢ b.divisors) (fun x : ℕ × ℕ => chi4 (x.1 * x.2))
    _ = ∑ x ∈ a.divisors ×ˢ b.divisors, chi4 x.1 * chi4 x.2 :=
        Finset.sum_congr rfl fun x _ => chi4_mul x.1 x.2
    _ = ∑ i ∈ a.divisors, ∑ j ∈ b.divisors, chi4 i * chi4 j :=
        Finset.sum_product a.divisors b.divisors (fun x : ℕ × ℕ => chi4 x.1 * chi4 x.2)
    _ = (∑ d ∈ a.divisors, chi4 d) * (∑ d ∈ b.divisors, chi4 d) := by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]

/-- For a prime p = 3 (mod 4) and odd exponent e, the signed divisor sum of p^e is 0. -/
lemma sum_chi4_prime_pow_three_odd {p e : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (hodd : Odd e) :
    ∑ d ∈ (p ^ e).divisors, chi4 d = 0 := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hpow : ∀ k : ℕ, chi4 (p ^ k) = (-1 : ℤ) ^ k := by
    intro k
    induction k with
    | zero => simp [chi4]
    | succ k ih =>
      rw [pow_succ, chi4_mul, ih, show chi4 p = -1 by simp [chi4, hp3], pow_succ]
  simp_rw [hpow]
  obtain ⟨m, rfl⟩ := hodd
  have hstep : ∀ t : ℕ, ∑ k ∈ Finset.range (2 * t + 2), (-1 : ℤ) ^ k = 0 := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show 2 * (t + 1) + 2 = (2 * t + 2) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp [pow_succ, pow_mul]
  exact hstep m

end OMA.P_oeis_a262766_R2_H1

theorem OMA.solution : OMA.R_oeis_a262766_R2.H1 := by
  intro r hr
  rcases hr with rfl | hpos
  · exact ⟨0, 0, by norm_num⟩
  · have hr_ne : r ≠ 0 := by
      intro hz; subst hz; simp at hpos
    have hcond : ∀ p ∈ r.primeFactors, p % 4 = 3 → Even (r.factorization p) := by
      intro p hp hp3
      by_contra hnot
      have hodd : Odd (r.factorization p) := Nat.not_even_iff_odd.mp hnot
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      let e := r.factorization p
      let m := r / p ^ e
      have hdv : p ^ e ∣ r := Nat.ordProj_dvd r p
      have hrm : p ^ e * m = r := Nat.mul_div_cancel' hdv
      have hcop : (p ^ e).Coprime m := by
        refine Nat.Coprime.pow_left e ?_
        rw [hp_prime.coprime_iff_not_dvd]
        intro hpm
        have hpe1 : p ^ (e + 1) ∣ r := by
          rw [← hrm, pow_succ]
          exact Nat.mul_dvd_mul_left (p ^ e) hpm
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp_prime hr_ne).mp hpe1
        omega
      have hzero : (∑ d ∈ r.divisors, OMA.P_oeis_a262766_R2_H1.chi4 d) = 0 := by
        rw [← hrm, OMA.P_oeis_a262766_R2_H1.sum_chi4_mul_of_coprime hcop,
          OMA.P_oeis_a262766_R2_H1.sum_chi4_prime_pow_three_odd hp_prime hp3 hodd, zero_mul]
      have hpos' : 0 < ∑ d ∈ r.divisors, OMA.P_oeis_a262766_R2_H1.chi4 d := hpos
      exact hpos'.ne' hzero
    obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr (fun q hq hq3 => by
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      rw [← Nat.factorization_def r hqp]
      exact hcond q hq hq3)
    exact ⟨(x : ℤ), (y : ℤ), by exact_mod_cast hxy⟩
