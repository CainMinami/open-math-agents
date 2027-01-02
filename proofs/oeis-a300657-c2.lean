import OMAStatements.S_oeis_a300657_c2
import Mathlib

/-!
Route. The inequality: A054024(n) is the summand d = n of the sum. For a prime power,
sigma(p^i) mod p^i = 1 + p + ... + p^(i-1), and summing these geometric sums over i <= k gives
Israel's formula (induction on k in the rationals). For p < q primes, the divisors of pq are 1, p, q
and pq, sigma(pq) = (p+1)(q+1) = pq + (1 + p + q) and 1 + p + q < pq because q > 3.
-/

namespace P300657
open OMA.S_oeis_a300657_c2 ArithmeticFunction Finset

lemma modpow (p i : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 1 (p ^ i) % p ^ i = ∑ j ∈ range i, p ^ j := by
  rw [sigma_one_apply_prime_pow hp, sum_range_succ, Nat.add_mod_right]
  apply Nat.mod_eq_of_lt
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, pow_succ]
    have := Nat.mul_le_mul_left (p ^ i) hp.two_le
    omega

lemma geo (p : ℕ) (hp : 2 ≤ p) (i : ℕ) : ((∑ j ∈ range i, p ^ j : ℕ) : ℚ) = ((p : ℚ) ^ i - 1) / ((p : ℚ) - 1) := by
  have h : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  push_cast
  rw [eq_div_iff h]
  exact geom_sum_mul _ _

lemma apk (p k : ℕ) (hp : p.Prime) :
    (a (p ^ k) : ℚ) = ((p : ℚ) ^ (k + 1) - (1 + k) * p + k) / ((p : ℚ) - 1) ^ 2 := by
  have h : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  rw [a, Nat.sum_divisors_prime_pow hp]
  simp_rw [modpow p _ hp]
  rw [Nat.cast_sum]
  induction k with
  | zero => field_simp; ring
  | succ k ih =>
    rw [sum_range_succ, ih]
    rw [geo p hp.two_le (k + 1)]
    field_simp
    push_cast
    ring

lemma ap (p : ℕ) (hp : p.Prime) : a p = 1 := by
  rw [a, Nat.Prime.sum_divisors hp, sigma_one_apply, Nat.Prime.sum_divisors hp]
  simp [Nat.add_mod_left, Nat.mod_eq_of_lt hp.one_lt]

lemma ap' {r : ℕ} (hr : r.Prime) : ArithmeticFunction.sigma 1 r % r = 1 := by
  rw [sigma_one_apply, Nat.Prime.sum_divisors hr, Nat.add_mod_left, Nat.mod_eq_of_lt hr.one_lt]

lemma apq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h3 : 3 < q) :
    a (p * q) = 3 + p + q := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (by omega)
  have hd : (p * q).divisors = {1, p, q, p * q} := by
    rw [Nat.divisors_mul, hp.divisors, hq.divisors]
    ext x; simp [Finset.mem_mul]; grind
  have p2 := hp.two_le
  have s : ArithmeticFunction.sigma 1 (p * q) % (p * q) = 1 + p + q := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply, sigma_one_apply,
      Nat.Prime.sum_divisors hp, Nat.Prime.sum_divisors hq]
    rw [show (p + 1) * (q + 1) = (1 + p + q) + p * q by ring, Nat.add_mod_right]
    apply Nat.mod_eq_of_lt; nlinarith
  have q2 := hq.two_le
  have pq : q < p * q := by nlinarith
  have n1 : 1 ∉ ({p, q, p * q} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton, not_or]; refine ⟨by omega, by omega, by omega⟩
  have n2 : p ∉ ({q, p * q} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton, not_or]; refine ⟨by omega, by omega⟩
  have n3 : q ∉ ({p * q} : Finset ℕ) := by
    simp only [mem_singleton]; omega
  rw [a, hd, sum_insert n1, sum_insert n2, sum_insert n3, sum_singleton, s, ap' hp, ap' hq]
  simp; omega

end P300657

open P300657 in
theorem OMA.solution : type_of% @OMA.S_oeis_a300657_c2.main := by
  refine ⟨fun n hn => ?_, ap, apq, apk⟩
  exact Finset.single_le_sum (f := fun d => ArithmeticFunction.sigma 1 d % d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n (by omega))
