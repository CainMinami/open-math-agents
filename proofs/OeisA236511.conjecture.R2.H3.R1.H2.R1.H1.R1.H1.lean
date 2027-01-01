import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H1_R1

-- Chebyshev lower bound psi(N) >= 0.9 N for N >= 2^25, via the classical combination
-- log(30m)! - log(15m)! - log(10m)! - log(6m)! + log m! (Chebyshev 1852).

open Real Finset
open ArithmeticFunction hiding log


lemma log_fact_sum (M : ℕ) :
    log (M.factorial : ℝ) = ∑ n ∈ Ioc 0 M, log (n : ℝ) := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hf := Nat.cast_pos (α:=ℝ) |>.2 k.factorial_pos
    rw [sum_Ioc_succ_top (Nat.zero_le k), Nat.factorial_succ, Nat.cast_mul,
      log_mul (by positivity) (by positivity), ← ih]
    ring

lemma log_fact_eq (M K : ℕ) (hMK : M ≤ K) :
    log (M.factorial : ℝ) =
      ∑ n ∈ Icc 1 K, vonMangoldt n * ((M / n : ℕ) : ℝ) := by
  rw [log_fact_sum]
  have h2 := sum_Ioc_mul_zeta_eq_sum vonMangoldt M
  rw [vonMangoldt_mul_zeta] at h2
  simp only [ArithmeticFunction.log_apply] at h2
  rw [h2]
  apply sum_subset
  · intro n hn
    simp only [mem_Ioc, mem_Icc] at hn ⊢
    omega
  · intro n hn hn'
    simp only [mem_Ioc, mem_Icc] at hn hn'
    simp [Nat.div_eq_of_lt (show M < n by lia)]

lemma coef_le (q : ℕ) :
    (q : ℝ) - ((q / 2 : ℕ) : ℝ) - ((q / 3 : ℕ) : ℝ) - ((q / 5 : ℕ) : ℝ)
      + ((q / 30 : ℕ) : ℝ) ≤ 1 := by
  have h : q + q / 30 ≤ 1 + q / 2 + q / 3 + q / 5 := by lia
  have h' := Nat.cast_le (α:=ℝ) |>.2 h
  simp only [Nat.cast_add,Nat.cast_one] at h'
  linarith

lemma comb_le_psi (m : ℕ) :
    log ((30 * m).factorial : ℝ) - log ((15 * m).factorial : ℝ)
      - log ((10 * m).factorial : ℝ) - log ((6 * m).factorial : ℝ)
      + log (m.factorial : ℝ) ≤
    ∑ n ∈ Icc 1 (30 * m), vonMangoldt n := by
  rw [log_fact_eq (30 * m) (30 * m) le_rfl, log_fact_eq (15 * m) (30 * m) (by lia),
    log_fact_eq (10 * m) (30 * m) (by lia), log_fact_eq (6 * m) (30 * m) (by lia),
    log_fact_eq m (30 * m) (by lia)]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have div (x y : ℕ) (h : 30 * m / y = x) : x / n = 30 * m / n / y := by
    rw [Nat.div_right_comm, h]
  rw [div (15*m) 2 (by lia), div (10*m) 3 (by lia),
    div (6*m) 5 (by lia), div m 30 (by lia)]
  linarith [mul_le_mul_of_nonneg_left (coef_le (30*m/n)) (show 0 ≤ vonMangoldt n from vonMangoldt_nonneg)]

lemma log_fact_lower (n : ℕ) :
    (n : ℝ) * log n - n ≤ log (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hf := Nat.cast_pos (α:=ℝ) |>.2 n.factorial_pos
  have h := log_le_log (by positivity) (pow_div_factorial_le_exp n hpos.le n)
  rw [log_exp, log_div (by positivity) (by positivity), log_pow] at h
  linarith

lemma log_fact_upper (n : ℕ) (hn : 1 ≤ n) :
    log (n.factorial : ℝ) ≤ (n : ℝ) * log n - n + log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hf := Nat.cast_pos (α:=ℝ) |>.2 k.factorial_pos
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    have h := one_sub_inv_le_log_of_pos (show 0 < ((k : ℝ) + 1) / k by positivity)
    rw [log_div (by positivity) (by positivity), inv_div] at h
    field_simp at h
    push_cast
    linarith

lemma log_le_aux (x : ℝ) (hx : 0 < x) : log x ≤ x / 1024 + 6 := by
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < x / 1024 by positivity)
  rw [log_div hx.ne' (by norm_num)] at h
  have h1024 : log 1024 = 10 * log 2 := by
    rw [show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, log_pow]; norm_num
  linarith [log_two_lt_d9]

lemma main_bound (m : ℕ) (hm : 1000 ≤ m) :
    (27 : ℝ) * m + 27 ≤ ∑ n ∈ Icc 1 (30 * m), vonMangoldt n := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by lia)
  have hmR : (1000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcomb := comb_le_psi m
  have l30 := log_fact_lower (30 * m)
  have l1 := log_fact_lower m
  have u15 := log_fact_upper (15 * m) (by lia)
  have u10 := log_fact_upper (10 * m) (by lia)
  have u6 := log_fact_upper (6 * m) (by lia)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at l30 u15 u10 u6
  have pair (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
      log (x*y*m) = log x + log y + log m := by
    rw [log_mul (mul_ne_zero hx hy) hm0.ne', log_mul hx hy]
  have f := log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0)
  have d30 := pair 2 15 (by norm_num) (by norm_num)
  have d15 := pair 3 5 (by norm_num) (by norm_num)
  have d10 := pair 2 5 (by norm_num) (by norm_num)
  have d6 := pair 2 3 (by norm_num) (by norm_num)
  norm_num at f d30 d15 d10 d6
  rw [d30, f] at l30
  rw [d15] at u15
  rw [d10] at u10
  rw [d6] at u6
  have bm := log_le_aux m hm0
  linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le hm0.le,
    mul_le_mul_of_nonneg_left log_three_gt_d9.le hm0.le,
    mul_le_mul_of_nonneg_left log_five_gt_d9.le hm0.le]



theorem OMA.solution : OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro N hN
  norm_num at hN
  have hdm := Nat.mul_div_le N 30
  have hb := main_bound (N / 30) (by lia)
  have hmono := sum_le_sum_of_subset_of_nonneg (f := λ n ↦ vonMangoldt n) (Icc_subset_Icc_right (a:=1) hdm) λ _ _ _ ↦ vonMangoldt_nonneg
  have hNR : (N : ℝ) ≤ 30 * ((N / 30 : ℕ) : ℝ) + 30 := by exact_mod_cast (show N ≤ 30 * (N / 30) + 30 by lia)
  linarith
