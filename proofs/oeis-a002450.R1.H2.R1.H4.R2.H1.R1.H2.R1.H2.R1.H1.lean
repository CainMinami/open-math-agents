import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R2_H1_R1_H2_R1_H2_R1

-- Step oeis-a002450.R1.H2.R1.H4.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a002450.R1.H2.R1.H4.R2.H1.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/155e4f4037d84f37187199ae69f7ac16a206edf1/reductions/oeis-a002450.R1.H2.R1.H4.R2.H1.R1.H2.R1.H2.R1.lean
-- The bound n ≤ 602 makes n its own remainder.
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ h _
  have : n = 479 := by omega
  subst n
  exact ⟨26, by decide +kernel⟩
