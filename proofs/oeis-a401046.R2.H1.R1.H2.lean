import OMAReductions.R_oeis_a401046_R2_H1_R1
import Mathlib

open Filter Topology

theorem OMA.solution : OMA.R_oeis_a401046_R2_H1_R1.H2 := by
  have lim : Tendsto (fun X : ℕ => (29952 : ℝ) * (Real.log X ^ 3 / X)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using h.const_mul 29952
  refine squeeze_zero' (Eventually.of_forall fun X =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by positivity)) ?_ lim
  filter_upwards [eventually_ge_atTop 2] with X hx
  have xp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  let L := Nat.log 2 ((4*X^2)^3)
  have b : 4*X^2 ≤ X^4 := by
    have sq : 4 ≤ X^2 := Nat.pow_le_pow_left hx 2
    calc
      _ ≤ X^2 * X^2 := Nat.mul_le_mul_right _ sq
      _ = _ := by ring
  have le : 2^L ≤ X^12 := by
    have pos : 0 < X := by omega
    refine (Nat.pow_log_le_self 2 (by positivity : (4*X^2)^3 ≠ 0)).trans ?_
    rw [show 12 = 4*3 by decide, pow_mul]
    gcongr
  have lg := Real.log_le_log (by positivity : (0:ℝ) < 2^L)
    (show (2:ℝ)^L ≤ (X:ℝ)^12 by exact_mod_cast le)
  rw [Real.log_pow, Real.log_pow] at lg
  norm_num at lg
  have lx := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ X by exact_mod_cast hx)
  have hl : (L : ℝ) + 1 ≤ 26 * Real.log X := by
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) L]
  change ((2*(4*X^2)*(L+1) : ℕ) : ℝ) * (12 * Real.log X)^2 / (X : ℝ)^3 ≤ _
  push_cast
  calc
    _ ≤ 2 * (4*(X:ℝ)^2) * (26 * Real.log X) * (12 * Real.log X)^2 / (X:ℝ)^3 := by
      gcongr
    _ = _ := by field_simp; ring
