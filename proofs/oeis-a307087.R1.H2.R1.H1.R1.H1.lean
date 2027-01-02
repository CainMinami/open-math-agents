import OMAReductions.R_oeis_a307087_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a307087_R1_H2_R1_H1_R1.H1 := by
  intro d hd hu
  let t := Real.sqrt (1+d)
  have hp : 0 < t := Real.sqrt_pos.2 (by linarith)
  have ht : t^2 = 1+d := Real.sq_sqrt (by linarith)
  have hb : (t+1)^2 ≤ 6 := by nlinarith
  have he : d^2 ≤ 6*(t-1)^2 := by
    calc
      d^2 = (t+1)^2*(t-1)^2 := by rw [show d = t^2-1 by linarith]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have hlog : Real.log (1+d) = 2*Real.log t := by
    rw [← ht,Real.log_pow]; norm_num
  nlinarith [Real.log_le_sub_one_of_pos hp]
