import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro m hlo hhi hmod hfilt _
  have hm : m = 50123 ∨ m = 50303 ∨ m = 50483 := by omega
  rcases hm with rfl | rfl | rfl
  · have h := hfilt 2 (by decide) (7, 3) (by decide) (by decide)
    exact absurd h (by decide)
  · have h := hfilt 0 (by decide) (11, 10) (by decide) (by decide)
    exact absurd h (by decide)
  · have h := hfilt 0 (by decide) (19, 18) (by decide) (by decide)
    exact absurd h (by decide)
