import OMAReductions.R_oeis_a092645_R1
import Mathlib.Analysis.SpecificLimits.Normed

open Filter

theorem OMA.solution : OMA.R_oeis_a092645_R1.H3 := by
  unfold OMA.R_oeis_a092645_R1.H3
  have h :=
    (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 10)).const_mul
      (Real.log 10)
  simp only [pow_one, mul_zero] at h
  refine h.congr fun n => ?_
  ring
