import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro i _ hi
  by_cases h : i < 435
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.rangeGood
      (a := 330 + 7 * ((i - 330) / 7)) (n := 7) ?_ (by omega) (by omega)
    have : (i - 330) / 7 < 15 := by omega
    generalize (i - 330) / 7 = k at *
    interval_cases k <;> decide +kernel
  refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.rangeGood (a := 435) (n := 5) ?_ (by omega) hi
  decide +kernel
