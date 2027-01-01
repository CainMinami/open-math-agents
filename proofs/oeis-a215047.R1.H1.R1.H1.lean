import OMAReductions.R_oeis_a215047_R1_H1_R1
import Mathlib

open OMA.S_oeis_a215047 Filter Topology MeasureTheory

private theorem logInt {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => (Real.log x)⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro x hx
  have h : 1 < x := ha.trans_le hx.1
  exact ((Real.continuousAt_log (by linarith : x ≠ 0)).inv₀
    (Real.log_pos h).ne').continuousWithinAt

private theorem betweenLogs (x y : ℝ) (hx : 2 ≤ x) (hy : x ≤ y) :
    (y - x) / Real.log y ≤ li y - li x ∧ li y - li x ≤ (y - x) / Real.log x := by
  have hi := logInt (show 1 < x by linarith) hy
  have he : li y - li x = ∫ t in x..y, (Real.log t)⁻¹ := by
    unfold li
    exact sub_eq_iff_eq_add'.mpr
      (intervalIntegral.integral_add_adjacent_intervals (logInt (by norm_num) hx) hi).symm
  rw [he]
  have lb := intervalIntegral.integral_mono_on hy
    (intervalIntegrable_const (c := (Real.log y)⁻¹)) hi (fun t ht =>
      inv_anti₀ (Real.log_pos (by linarith [ht.1] : 1 < t))
        (Real.log_le_log (by linarith [ht.1]) ht.2))
  have ub := intervalIntegral.integral_mono_on hy hi
    (intervalIntegrable_const (c := (Real.log x)⁻¹)) (fun t ht =>
      inv_anti₀ (Real.log_pos (by linarith : 1 < x)) (Real.log_le_log (by linarith) ht.1))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using And.intro lb ub
theorem OMA.solution : OMA.R_oeis_a215047_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a215047_R1_H1_R1.H1
  intro w
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hw : ∀ᶠ n in atTop, 0 < w n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold w
    positivity
  refine ⟨?_, hw, ?_⟩
  · simpa only [w, pow_one, zero_mul] using
      (tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 10 by norm_num)).mul_const
        (Real.log 10 / 9)
  have hb : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / (n + 1) ≤ (li ((10 : ℝ)^(n+1)) - li ((10 : ℝ)^n)) * w n ∧
      (li ((10 : ℝ)^(n+1)) - li ((10 : ℝ)^n)) * w n ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0, hw] with n hn hw'
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hx : (2 : ℝ) ≤ 10 ^ n := by
      calc
        _ ≤ (10 : ℝ)^1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
    have hy : (10 : ℝ)^n ≤ 10^(n+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    obtain ⟨h₁, h₂⟩ := betweenLogs _ _ hx hy
    constructor
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₁ hw'.le)
      unfold w
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
      ring
    · refine le_trans (mul_le_mul_of_nonneg_right h₂ hw'.le) (le_of_eq ?_)
      unfold w
      rw [Real.log_pow, pow_succ]
      field_simp
      ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_natCast_div_add_atTop (1 : ℝ))
    tendsto_const_nhds (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)
