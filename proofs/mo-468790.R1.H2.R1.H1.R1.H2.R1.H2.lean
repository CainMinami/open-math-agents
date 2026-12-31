import OMAReductions.R_mo_468790_R1_H2_R1_H1_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Vacuous: no K satisfies 300 < K and K ≤ 300.

theorem OMA.solution : OMA.R_mo_468790_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro K hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
