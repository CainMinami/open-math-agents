import OMAReductions.R_mo_224254_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Idea: for 800 < n ≤ 1600 only a crude lower bound is needed. Since `pi2 n ≥ 0` and
`twinConst ≤ 1`, it suffices to show `2 * ∫_2^n dx/log²x < log(n+2)² √(n+2)`.
Splitting at 8 (`log x ≥ 1/2` below, `log x ≥ 2` above), the integral is at most
`4 * 6 + 1592 / 4 = 422`, while `log(n+2)² √(n+2) ≥ 6² · 28 > 1000`.
-/

namespace Mo224

open OMA.S_mo_224254

lemma twinConst_le_one : twinConst ≤ 1 := by
  refine tprod_le_of_prod_le' le_rfl fun s =>
    Finset.prod_le_one (fun p _ => ?_) fun p _ => sub_le_self _ (by positivity)
  have h : (3 : ℝ) ≤ p.1 := by exact_mod_cast p.2.2
  exact sub_nonneg.2 (div_le_one_of_le₀ (by nlinarith) (sq_nonneg _))

lemma integrable_of (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => 1 / Real.log x ^ 2) MeasureTheory.volume a b := by
  have h : ∀ x ∈ Set.uIcc a b, 1 < x := fun x hx => by
    rw [Set.uIcc_of_le hab] at hx
    linarith [hx.1]
  exact intervalIntegral.intervalIntegrable_one_div
    (fun x hx => (pow_pos (Real.log_pos (h x hx)) 2).ne')
    ((continuousOn_id.log fun x hx => (zero_lt_one.trans (h x hx)).ne').pow 2)

lemma bound (a b k : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (hk : 0 < k) (h : k ≤ Real.log a) :
    ∫ x in a..b, 1 / Real.log x ^ 2 ≤ 1 / k ^ 2 * (b - a) := by
  have := intervalIntegral.integral_mono_on hab (integrable_of a b ha hab)
    (intervalIntegrable_const (c := 1 / k ^ 2)) fun x hx =>
    one_div_le_one_div_of_le (pow_pos hk 2) (pow_le_pow_left₀ hk.le
      (h.trans (Real.log_le_log (by linarith) hx.1)) 2)
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

end Mo224

open Mo224 OMA.S_mo_224254 in

theorem OMA.solution : OMA.R_mo_224254_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn800 hn1600
  have hn800r : (800 : ℝ) < n := by exact_mod_cast hn800
  have hn1600r : (n : ℝ) ≤ 1600 := by exact_mod_cast hn1600
  have h2 := Real.log_two_gt_d9
  have h8 : 2 ≤ Real.log (2 ^ 3) := by
    rw [Real.log_pow]
    push_cast
    linarith
  have hI1 := bound 2 (2 ^ 3) (1 / 2) le_rfl (by norm_num) (by norm_num) (by linarith)
  have hI2 := bound (2 ^ 3) n 2 (by norm_num) (by linarith) two_pos h8
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (integrable_of 2 (2 ^ 3) le_rfl (by norm_num))
    (integrable_of (2 ^ 3) n (by norm_num) (by linarith))
  have hP := mul_le_of_le_one_left (intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
    (f := fun x => 1 / Real.log x ^ 2) (a := 2) (b := n) (by linarith) fun x _ => by positivity)
    twinConst_le_one
  have h9 := Real.log_le_log (show (0 : ℝ) < 2 ^ 9 by norm_num)
    (show (2 : ℝ) ^ 9 ≤ n + 2 by linarith)
  rw [Real.log_pow] at h9
  push_cast at h9
  have hlog : 6 ≤ Real.log (n + 2) := by linarith
  have hR := mul_le_mul (pow_le_pow_left₀ (by norm_num) hlog 2)
    (Real.le_sqrt_of_sq_le (show (28 : ℝ) ^ 2 ≤ n + 2 by linarith)) (by norm_num) (sq_nonneg _)
  have hpi : (0 : ℝ) ≤ pi2 n := Nat.cast_nonneg _
  linarith
