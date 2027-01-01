import OMAReductions.R_oeis_a274987_R2
import Mathlib

/-! The two elementary Chebyshev bounds leave a margin of m log 2,
half of which suffices for the error at the upper endpoint. -/

open Filter Real Chebyshev Finset

private lemma error_bound : ∀ᶠ x : ℝ in atTop,
    log (x+1) + 2 * √x * log x ≤ log 2 / 6 * x := by
  have hc : 0 < log 2 / 24 := by positivity
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound hc] with x hx h
  have hl := log_nonneg (show 1 ≤ x by linarith)
  have hs : 1 ≤ √x := one_le_sqrt.mpr (by linarith)
  simp only [Real.norm_eq_abs, abs_of_nonneg hl, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg x)] at h
  have ha := log_le_log (by linarith : 0 < x+1) (show x+1 ≤ x^2 by nlinarith)
  rw [Real.log_pow] at ha
  push_cast at ha
  calc
    _ ≤ 4 * √x * log x := by nlinarith [le_mul_of_one_le_left hl hs]
    _ ≤ 4 * √x * (log 2 / 24 * √x) := by gcongr
    _ = _ := by rw [show 4 * √x * (log 2 / 24 * √x) = log 2 / 6 * (√x)^2 by ring,
                    Real.sq_sqrt (by linarith)]

theorem OMA.solution : OMA.R_oeis_a274987_R2.H1 := by
  apply eventually_atTop.1
  have ht : Tendsto (fun m : ℕ => ((↑(3*m:ℕ)):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := id) (fun m => by
      change m ≤ 3*m
      omega) tendsto_id)
  filter_upwards [ht.eventually error_bound] with m he
  have hsub : Nat.primesLE m ⊆ Nat.primesLE (3*m) := by
    intro p hp
    simp only [Nat.mem_primesLE] at hp ⊢
    grind
  rw [Finset.sum_sdiff_eq_sub hsub, ← theta_eq_sum_primesLE_log, ← theta_eq_sum_primesLE_log]
  have hu := theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) m)
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at hu
  have hl := theta_ge (3*m)
  push_cast at he hu hl ⊢
  linarith


