import OMAReductions.R_oeis_a350120_R1_H1_R1

-- The second difference at 0,1,2 equals twice the leading coefficient.
theorem OMA.solution : OMA.R_oeis_a350120_R1_H1_R1.H2 := by
  intro A B D hc p hp
  by_contra! h
  have h0 : p ∣ D := by simpa using h 0
  have h1 : p ∣ A+B+D := by simpa using h 1
  have h2 : p ∣ A*4+B*2+D := by simpa using h 2
  apply Nat.not_coprime_of_dvd_of_dvd hp.one_lt h0 _ hc
  have hd := Nat.dvd_sub (dvd_add h2 h0) (dvd_mul_of_dvd_right h1 2)
  rwa [show A*4+B*2+D+D - 2*(A+B+D) = 2*A by omega] at hd
