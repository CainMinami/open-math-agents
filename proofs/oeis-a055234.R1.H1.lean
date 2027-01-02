import OMAReductions.R_oeis_a055234_R1

theorem OMA.solution : OMA.R_oeis_a055234_R1.H1 := by
  intro n hn hle
  interval_cases n
  · use 1; decide
  · use 3; decide
  · use 2; decide
  · use 14; decide
  · use 56; decide
  · use 6; decide
