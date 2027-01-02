import OMAReductions.R_OeisA101779_conjecture_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The seven values of i * 2894220 - 1 are all prime. -/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA101779_conjecture_R1_H2_R1.H1 := by
  intro n _ he
  subst n
  refine ⟨2894219, ?_⟩
  intro i lo hi
  interval_cases i <;> norm_num
