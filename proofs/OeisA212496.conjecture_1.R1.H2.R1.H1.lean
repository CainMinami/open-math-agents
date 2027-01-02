import OMAReductions.R_OeisA212496_conjecture_1_R1_H2_R1

-- Credit: @charlesbreeze with GPT-6
-- Reduction by @thread3d
-- Ancestor reduction by @dogaozden
theorem OMA.solution : OMA.R_OeisA212496_conjecture_1_R1_H2_R1.H1 := by
  intro n _ hn
  subst n
  simp only [OeisA212496.a, ArithmeticFunction.cardFactors_apply]
  decide +kernel
