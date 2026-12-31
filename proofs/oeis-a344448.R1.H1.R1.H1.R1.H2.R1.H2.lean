import OMAReductions.R_oeis_a344448_R1_H1_R1_H1_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Vacuous: no k satisfies 300 < k and k ≤ 300.

theorem OMA.solution : OMA.R_oeis_a344448_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro k hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
