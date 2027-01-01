import OMAReductions.R_Erdos723_erdos_723_R1_H3_R1_H4_R1_H1_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Vacuous: no n satisfies 300 < n and n ≤ 300.

theorem OMA.solution : OMA.R_Erdos723_erdos_723_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro n hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
