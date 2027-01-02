import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  by intro m hlo hhi _ _ _ _ hfac; have hdvd : 7 ^ 4 ∣ m := dvd_trans (Nat.pow_dvd_pow 7 hfac) (Nat.ordProj_dvd m 7); have := Nat.le_of_dvd (by omega) hdvd; norm_num at this; omega
