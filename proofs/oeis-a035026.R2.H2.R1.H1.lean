import OMAReductions.R_oeis_a035026_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Count ordered prime pairs with sum 994. -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a035026_R2_H2_R1.H1 := by
  intro n _ hn
  subst n
  decide +kernel
