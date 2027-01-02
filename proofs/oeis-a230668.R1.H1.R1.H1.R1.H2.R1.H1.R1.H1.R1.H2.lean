import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro m hlo hhi hmod hfilt _
  have hm : m = 50663 ∨ m = 50843 ∨ m = 51023 := by omega
  rcases hm with rfl | rfl | rfl
  · have h := hfilt 0 (by decide) (29, 28) (by decide) (by decide)
    exact absurd h (by decide)
  · have h := hfilt 0 (by decide) (13, 12) (by decide) (by decide)
    exact absurd h (by decide)
  · have h := hfilt 0 (by decide) (7, 3) (by decide) (by decide)
    exact absurd h (by decide)
