import OMAReductions.R_Erdos82_erdos_82_R2_H2_R2_H2_R1_H2_R1

-- Credit: @charlesbreeze
-- Credit: @adavidzh for the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3cdbd75fe3c9fa042f741ad29716855ca30f653d/reductions/Erdos82.erdos_82.R2.H2.R2.H2.R1.H2.R1.lean
-- The even subcase retains the parent's oddness hypothesis.
theorem OMA.solution : OMA.R_Erdos82_erdos_82_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro K even odd
  exact (odd even).elim
