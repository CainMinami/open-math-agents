import OMAReductions.R_oeis_a393438_R1

theorem OMA.solution : OMA.R_oeis_a393438_R1.H2 := by
  unfold OMA.R_oeis_a393438_R1.H2
  intro m h _ he
  exact absurd (Nat.even_iff.mp he) h
