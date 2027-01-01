import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Vacuous: no d satisfies 300 < d and d ≤ 300.

theorem OMA.solution : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro d hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
