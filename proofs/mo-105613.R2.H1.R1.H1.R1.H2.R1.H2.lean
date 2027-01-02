import OMAReductions.R_mo_105613_R2_H1_R1_H1_R1_H2_R1

/-!
The range hypotheses `300 < n` and `n ≤ 300` are contradictory.
-/

theorem OMA.solution : OMA.R_mo_105613_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro n h1 h2
  omega
