import OMAReductions.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H2_R1

-- Credit: @djinyus
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/243573

/-!
For gaps starting below 64^n, compare two truncated power sums. If every gap
were at most 9 n², both truncations would be inactive and the ratio of
the sums could be at most (9 n²)^n. The estimates below separate them
since 9 * 640 < 6000. The caps limit the influence of exceptional gaps.

Motivation only: for exponential gaps of mean n log 64, Stirling's formula
suggests the scale 64 (r log 64 / e)^r for the nth root of the order-rn
sum divided by n^(2r). This is about 599 for r = 2 and 6190 for r = 3.
Both estimates for actual primes are open hypotheses here.
-/

namespace OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H2_R1_H1_R1

open Finset Filter

def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (∑ i ∈ range (Nat.primeCounting' (64 ^ n)), (min (primeGap i) (9 * n ^ 2)) ^ (2 * n)) ≤
      (640 * n ^ 4) ^ n

def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (6000 * n ^ 6) ^ n ≤
      ∑ i ∈ range (Nat.primeCounting' (64 ^ n)), (min (primeGap i) (13 * n ^ 2)) ^ (3 * n)

lemma gap_of_moments (s : Finset ℕ) (n : ℕ) (hn : 0 < n)
    (upper : (∑ i ∈ s, (min (primeGap i) (9 * n ^ 2)) ^ (2 * n)) ≤ (640 * n ^ 4) ^ n)
    (lower : (6000 * n ^ 6) ^ n ≤ ∑ i ∈ s, (min (primeGap i) (13 * n ^ 2)) ^ (3 * n)) :
    9 * n ^ 2 < s.sup primeGap := by
  by_contra! h
  have contra : (6000 * n ^ 6) ^ n ≤ (5760 * n ^ 6) ^ n := by
    calc
      _ ≤ ∑ i ∈ s, (min (primeGap i) (13 * n ^ 2)) ^ (3 * n) := lower
      _ ≤ ∑ i ∈ s, (9 * n ^ 2) ^ n * (min (primeGap i) (9 * n ^ 2)) ^ (2 * n) := by
        apply sum_le_sum
        intro i hi
        have cap : primeGap i ≤ 9 * n ^ 2 := (le_sup (f := primeGap) hi).trans h
        rw [min_eq_left (show primeGap i ≤ 13 * n ^ 2 by omega), min_eq_left cap,
          show 3 * n = n + 2 * n by omega, pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cap n)
      _ = (9 * n ^ 2) ^ n * ∑ i ∈ s, (min (primeGap i) (9 * n ^ 2)) ^ (2 * n) := by
        rw [Finset.mul_sum]
      _ ≤ (9 * n ^ 2) ^ n * (640 * n ^ 4) ^ n := Nat.mul_le_mul_left _ upper
      _ = (5760 * n ^ 6) ^ n := by rw [← mul_pow]; congr 1; ring
  exact (not_lt_of_ge contra) (Nat.pow_lt_pow_left
    (Nat.mul_lt_mul_of_pos_right (by decide : 5760 < 6000) (by positivity)) hn.ne')

lemma scale_log (n : ℕ) (hn : 100 ≤ n) :
    (Real.log ((64 : ℝ) ^ (n + 1))) ^ 2 ≤ 18 * (n : ℝ) ^ 2 := by
  have log64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have hb : Real.log 64 ≤ 417 / 100 := by linarith [Real.log_two_lt_d9]
  have h : Real.log ((64 : ℝ) ^ (n + 1)) ≤ 423 / 100 * n := by
    rw [Real.log_pow]
    push_cast
    calc
      _ ≤ ((n : ℝ) + 1) * (417 / 100) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := by linarith [show (100 : ℝ) ≤ n by exact_mod_cast hn]
  have hp := Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 64) (n := n + 1))
  exact (pow_le_pow_left₀ hp h 2).trans (by nlinarith [sq_nonneg (n : ℝ)])

lemma bracket (N : ℕ) (x : ℝ) (hx : (64 : ℝ) ^ (max N 100) ≤ x) :
    ∃ n : ℕ, max N 100 ≤ n ∧ (64 : ℝ) ^ n ≤ x ∧ x < (64 : ℝ) ^ (n + 1) := by
  classical
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt x (show (1 : ℝ) < 64 by norm_num)
  have ex : ∃ k : ℕ, x < (64 : ℝ) ^ (k + 1) :=
    ⟨m, hm.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))⟩
  let n := Nat.find ex
  have hi : x < (64 : ℝ) ^ (n + 1) := Nat.find_spec ex
  have hn : max N 100 ≤ n := by
    by_contra! bad
    exact (not_le_of_gt hi) ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 64)
      (show n + 1 ≤ max N 100 by omega)).trans hx)
  refine ⟨n, hn, ?_, hi⟩
  by_contra! lt
  have prev := Nat.find_min ex (show n - 1 < n by omega)
  rw [show n - 1 + 1 = n by omega] at prev
  exact prev lt

theorem main : H1 → H2 → OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H2_R1.H1 := by
  intro upper lower ε _ hε
  unfold H1 at upper
  unfold H2 at lower
  obtain ⟨N, hN⟩ := eventually_atTop.1 (upper.and lower)
  filter_upwards [eventually_ge_atTop ((64 : ℝ) ^ (max N 100))] with x hx
  obtain ⟨n, hn, lo, hi⟩ := bracket N x hx
  obtain ⟨hu, hl⟩ := hN n (by omega)
  have gap : 9 * n ^ 2 ≤ sup_primeGap ((64 : ℝ) ^ n) := by
    have hc : ⌈(64 : ℝ) ^ n⌉₊ = (64 : ℕ) ^ n := by
      rw [show (64 : ℝ) ^ n = ↑((64 : ℕ) ^ n) by norm_cast, Nat.ceil_natCast]
    unfold sup_primeGap
    rw [hc]
    exact (gap_of_moments _ n (by omega) hu hl).le
  have hx1 : 1 ≤ x := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 64)).trans lo
  calc
    _ ≤ 1 / 2 * (Real.log x) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ 1 / 2 * (Real.log ((64 : ℝ) ^ (n + 1))) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hx1)
        (Real.log_le_log (by linarith) hi.le) 2) (by norm_num)
    _ ≤ 9 * (n : ℝ) ^ 2 := by linarith [scale_log n (by omega)]
    _ ≤ (sup_primeGap x : ℝ) := by exact_mod_cast gap.trans (sup_primeGap_mono lo)

end OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H2_R1_H1_R1
