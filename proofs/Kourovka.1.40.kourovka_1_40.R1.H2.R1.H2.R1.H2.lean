import OMAReductions.R_Kourovka_1_40_kourovka_1_40_R1_H2_R1_H2_R1

-- Step Kourovka.1.40.kourovka_1_40.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Kourovka.1.40.kourovka_1_40.R1.H2.R1.H2.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_Kourovka_1_40_kourovka_1_40_R1_H2_R1_H2_R1.H2 := by
  intro G _ H K hn
  exact (hn ⟨1⟩).elim
