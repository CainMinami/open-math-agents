import OMAReductions.R_oeis_a030700_R1
import Mathlib

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a030700_R1.H1 := by
  unfold OMA.R_oeis_a030700_R1.H1 OMA.S_oeis_a030700.IsTerm
  decide +kernel
