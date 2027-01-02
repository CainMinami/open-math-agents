import OMAReductions.R_oeis_a081169_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a081169.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a081169.R1.H1.R1.H2.R1.H2.R1
-- Credit: @mikkolaaks0

-- Source: https://oeis.org/A081169
-- A common descent time also covers 517 and 537, the two excluded lifts.
-- The five images at step 57 are 467, 2, 13, 7 and 1, respectively.

theorem OMA.solution : OMA.R_oeis_a081169_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro y hlo hhi _ _ hr _
  have hy : y = 513 ∨ y = 517 ∨ y = 529 ∨ y = 537 ∨ y = 545 := by omega
  refine ⟨57, ?_⟩
  rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
