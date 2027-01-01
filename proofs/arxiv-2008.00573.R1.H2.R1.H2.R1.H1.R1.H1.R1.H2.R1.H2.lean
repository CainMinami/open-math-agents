import OMAReductions.R_arxiv_2008_00573_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! The hypotheses `300 < e` and `e ≤ 300` are contradictory, so the step holds vacuously. -/

theorem OMA.solution : OMA.R_arxiv_2008_00573_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro e n m h1 h2
  exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
