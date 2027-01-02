import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @charlesbreeze with GPT-6 for the contradiction proof.
-- Credit: @adavidzh for the parent reduction.

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k he ho
  exact (ho he).elim
