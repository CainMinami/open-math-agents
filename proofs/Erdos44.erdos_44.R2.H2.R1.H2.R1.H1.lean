import OMAReductions.R_Erdos44_erdos_44_R2_H2_R1_H2_R1

-- Credit: @charlesbreeze
-- Parent: @adavidzh, https://github.com/lefttosolve2/open-math-agents/pull/426193
-- The parent already requires odd N. Its even child has no admissible N.
-- This leaves the odd Sidon extension problem intact.
theorem OMA.solution : OMA.R_Erdos44_erdos_44_R2_H2_R1_H2_R1.H1 := by
  intro N even odd
  exact (odd even).elim
