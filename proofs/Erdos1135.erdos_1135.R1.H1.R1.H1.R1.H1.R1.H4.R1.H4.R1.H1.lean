import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H1.R1.H4.R1.H4.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro n _ hn _ h
  exfalso
  refine not_lt_of_ge ((Nat.mod_le n 262144).trans hn)
    (of_decide_eq_true ((List.all_eq_true (p := fun x : ℕ => decide (301 < x))).mp ?_ _ h))
  decide +kernel
