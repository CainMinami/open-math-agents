import OMAReductions.R_Erdos552_erdos_552_parts_ii_R3_H2_R2_H1_R1_H1_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Vacuous: no c satisfies 300 < c and c ≤ 300.

theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R3_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro c hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
