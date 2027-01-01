import OMAReductions.R_oeis_a344338_R1_H2_R2_H2_R1

-- Step oeis-a344338.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a344338.R1.H2.R2.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ n b v : ℕ, 0 < n → 0 < v →     let S := ∑ j ∈ range v, (b+j)^n     sInf {c : ℕ | c^(n+1) + (n+1)*S < (c+v)^(n+1)} = b

theorem OMA.solution : OMA.R_oeis_a344338_R1_H2_R2_H2_R1.H1 :=
  OMA.R_oeis_a344338_R1_H2_R2_H2_R1.inversion

