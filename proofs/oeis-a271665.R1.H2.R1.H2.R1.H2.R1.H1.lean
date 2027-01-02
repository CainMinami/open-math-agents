import OMAReductions.R_oeis_a271665_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a271665.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a271665.R1.H2.R1.H2.R1.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ n : ℕ, 450 < n → n ≤ 600 → n % 4 = 2 → ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w^2+4*x*y+8*y*z+32*z*x)

theorem OMA.solution : OMA.R_oeis_a271665_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a271665_R1_H2_R1_H2_R1_H2_R1.H1_holds

