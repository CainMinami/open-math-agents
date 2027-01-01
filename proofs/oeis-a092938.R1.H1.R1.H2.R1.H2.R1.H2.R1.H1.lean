import OMAReductions.R_oeis_a092938_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The band 600 < k ≤ 1200 gives 6k+1 ≤ 7201, which contradicts 2·10^18 < 6k+1. -/

theorem OMA.solution : OMA.R_oeis_a092938_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k _ hk hbig
  norm_num at hbig
  omega
