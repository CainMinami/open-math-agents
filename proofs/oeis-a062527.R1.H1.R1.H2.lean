import OMAReductions.R_oeis_a062527_R1_H1_R1
import Mathlib

/-! Local separation for collisions in Pascal's triangle. -/

open OMA.R_oeis_a062527_R1

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_oeis_a062527_R1_H1_R1.H2 := by
  intro d e f g j A B he hg hA hsum G hu hv hu' hv'
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hgg : (0 : ℝ) < g := by positivity
  have hg' : (g : ℝ)+e ≤ G := by
    unfold G
    linarith [(show (0:ℝ) ≤ d by positivity), (show (0:ℝ) ≤ f by positivity)]
  have hd : (d : ℝ)+e ≤ G := by
    unfold G
    linarith [(show (0:ℝ) ≤ g by positivity), (show (0:ℝ) ≤ f by positivity)]
  have hG : 0 < G := by linarith
  have hga : 1/2 ≤ G*A := by
    linarith [mul_le_mul_of_nonneg_right hd hA.le,
      mul_le_mul_of_nonneg_left hsum (show (0:ℝ) ≤ e by positivity)]
  have hpos : (f : ℝ)*e < (d : ℝ)*g := by
    apply lt_of_mul_lt_mul_right _ hA.le
    linarith [mul_pos hgg hu, mul_pos (show (0:ℝ) < e by positivity) hv]
  have hnat : f*e+1 ≤ d*g := Nat.succ_le_of_lt (by exact_mod_cast hpos)
  have hdet : (f : ℝ)*e+1 ≤ (d : ℝ)*g := by exact_mod_cast hnat
  have hja : j*A ≤ 2*G^3 := by
    linarith [mul_le_mul_of_nonneg_left hu' hgg.le,
      mul_le_mul_of_nonneg_left hv' (show (0:ℝ) ≤ e by positivity),
      mul_le_mul_of_nonneg_right hdet (show (0:ℝ) ≤ j*A by positivity),
      mul_le_mul_of_nonneg_right hg' (sq_nonneg G)]
  linarith [mul_le_mul_of_nonneg_left hja hG.le,
    mul_le_mul_of_nonneg_left hga (show (0:ℝ) ≤ j by positivity)]
