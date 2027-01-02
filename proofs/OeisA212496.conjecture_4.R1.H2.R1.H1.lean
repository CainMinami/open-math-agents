import OMAReductions.R_OeisA212496_conjecture_4_R1_H2_R1

open scoped ArithmeticFunction.Omega

theorem OMA.solution : OMA.R_OeisA212496_conjecture_4_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  simp only [OeisA212496.b, ArithmeticFunction.cardFactors_apply]
  decide +kernel
