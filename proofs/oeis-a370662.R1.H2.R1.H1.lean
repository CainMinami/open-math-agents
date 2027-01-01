import OMAReductions.R_oeis_a370662_R1_H2_R1
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark

/-- Finite band `9 ≤ r ≤ 309`, `r` odd: the base-3 expansion of
`2 ^ r - 1` always contains a digit `2`. Kernel `decide` over the
finite range. -/
theorem OMA.solution : OMA.R_oeis_a370662_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a370662_R1_H2_R1.H1
  set_option maxRecDepth 16384 in decide
