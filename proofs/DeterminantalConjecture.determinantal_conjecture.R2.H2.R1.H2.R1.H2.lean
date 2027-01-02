import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R2_H2_R1_H2_R1

-- Step DeterminantalConjecture.determinantal_conjecture.R2.H2.R1.H2.R1.H2: hypothesis H2 of reduction DeterminantalConjecture.determinantal_conjecture.R2.H2.R1.H2.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro n _ _ hn hcard
  exfalso
  apply hn
  rw [← Fintype.card_pos_iff]
  omega
