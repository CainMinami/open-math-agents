import OMAReductions.R_Erdos242_erdos_242_R1_H1_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-! The only `p` with `450 < p ≤ 600`, `p % 24 = 1` and `p % 5 = 1` is `481 = 13 * 37`, which is
not prime, so the hypotheses are contradictory. -/

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R2_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos242_erdos_242_R1_H1_R2_H1_R1_H2_R1_H1_R1.H2
  intro p h1 h2 hp h24 h5
  exfalso
  have h481 : p = 481 := by omega
  subst h481
  norm_num at hp
