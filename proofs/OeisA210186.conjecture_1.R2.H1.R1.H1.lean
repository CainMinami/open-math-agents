import OMAReductions.R_OeisA210186_conjecture_1_R2_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- Use the value at two from the statement library. -/

theorem OMA.solution : OMA.R_OeisA210186_conjecture_1_R2_H1_R1.H1 := by
  intro n _ hn
  subst n
  rw [OeisA210186.a_2]
  decide
