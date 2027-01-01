import OMAReductions.R_oeis_a291455_R1
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark

/-- The finite band `n < 150` is proved in the parent reduction as `H1_holds`
(explicit quadruples checked by the kernel). -/
theorem OMA.solution : OMA.R_oeis_a291455_R1.H1 :=
  OMA.R_oeis_a291455_R1.H1_holds
