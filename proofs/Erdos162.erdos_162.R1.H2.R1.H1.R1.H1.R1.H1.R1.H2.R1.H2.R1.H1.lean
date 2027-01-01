import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @adavidzh (reduction)
-- Credit: GPT-6 (Lean proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/431692
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5cb899038d4ce98dbac41b745503fcfb6f1fb8bc/reductions/Erdos162.erdos_162.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro x h0 h1
  exact (h1 h0).elim
