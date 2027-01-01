import OMAReductions.R_oeis_a271714_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a271714.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a271714.R1.H2.R1.H2.R1.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ n : ℕ, 450 < n → n ≤ 600 → n % 4 = 2 → ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare ((10*w+5*x)^2+(12*y+36*z)^2)

theorem OMA.solution : OMA.R_oeis_a271714_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a271714_R1_H2_R1_H2_R1_H2_R1.H1_holds

