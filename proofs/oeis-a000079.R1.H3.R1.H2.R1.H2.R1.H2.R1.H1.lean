import OMAReductions.R_oeis_a000079_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A000079 (hailstone restatement)
-- Credit: @rabdelaal (statement), @dogaozden and @joe-salamy-2 (parent reductions)
-- Credit: @walterreade (bounded split, https://lefttosolve.com/r/164101)
-- The interval and residue conditions alone suffice, even before the exclusions.
theorem OMA.solution : OMA.R_oeis_a000079_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi residues _
  have hn : n = 303 ∨ n = 367 ∨ n = 463 ∨ n = 495 ∨ n = 559 := by omega
  refine ⟨45, ?_⟩
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
