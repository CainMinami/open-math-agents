import OMAReductions.R_oeis_a322154_R1

theorem OMA.solution : OMA.R_oeis_a322154_R1.H1 := by
  intro N q k n heven _ hodd _ _ _ _ _
  have := Nat.odd_iff.mp hodd
  omega
