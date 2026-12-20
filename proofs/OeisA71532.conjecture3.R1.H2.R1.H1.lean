import OMAReductions.R_OeisA71532_conjecture3_R1_H2_R1
import Mathlib

-- Step OeisA71532.conjecture3.R1.H2.R1.H1: hypothesis H1 of reduction OeisA71532.conjecture3.R1.H2.R1

/-!
# OeisA71532.conjecture3.R1.H2.R1.H1

Bridge: `log n ≤ Nat.log 2 n + 1`, so `(log n) ^ 2 ≤ (Nat.log 2 n + 1) ^ 2 ≤ k * a n` and
`a n / (log n) ^ 2 ≥ 1 / k` for `n ≥ 2`.
-/

open OeisA71532 in
theorem OMA.solution : OMA.R_OeisA71532_conjecture3_R1_H2_R1.H1 := by
  rintro ⟨k, N, hk, h⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / k, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (N + 2)] with n hn
  have hR : (((Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) ≤ k * a n := by exact_mod_cast h n (by omega)
  have hp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (show (n : ℝ) ≤ 2 ^ (Nat.log 2 n + 1) by
    exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n).le)
  rw [Real.log_pow] at hl
  have hsq := pow_le_pow_left₀ hp.le (hl.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (Real.log_two_lt_d9.le.trans (by norm_num)))) 2
  rw [div_le_div_iff₀ hk' (by positivity)]
  push_cast at hR hsq
  linarith
