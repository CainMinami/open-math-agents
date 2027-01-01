import OMAReductions.R_arxiv_2008_00573_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! The stated lower and upper bounds are incompatible. -/

theorem OMA.solution : OMA.R_arxiv_2008_00573_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro e n m lo hi
  omega
