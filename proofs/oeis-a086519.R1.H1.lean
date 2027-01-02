import OMAReductions.R_oeis_a086519_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- An even prime is 2, and 2 % 12 = 2, not 7: the hypotheses cannot all hold.

theorem OMA.solution : OMA.R_oeis_a086519_R1.H1 := by
  intro p hp hpr h7
  rcases hpr.eq_two_or_odd with h | h
  · subst h; norm_num at h7
  · omega
