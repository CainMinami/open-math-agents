import OMAReductions.R_oeis_a072124_R1_H2_R1_H1_R1
import Mathlib

/-! Add one selected position at a time. -/

theorem OMA.solution : OMA.R_oeis_a072124_R1_H2_R1_H1_R1.H1 := by
  intro L w
  induction L with
  | nil => simp
  | cons d L ih =>
    simp at ih
    dsimp only
    by_cases h1 : d = 1
    · subst d
      simp [ih, add_mul]
      omega
    by_cases h2 : d = 2
    · subst d
      simp [ih, add_mul]
      omega
    by_cases h4 : d = 4
    · subst d
      simp [ih, add_mul]
      omega
    simp [ih, h1, h2, h4]
