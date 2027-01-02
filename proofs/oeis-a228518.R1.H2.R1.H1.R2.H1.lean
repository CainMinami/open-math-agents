import OMAReductions.R_oeis_a228518_R1_H2_R1_H1_R2

-- Step oeis-a228518.R1.H2.R1.H1.R2.H1: hypothesis H1 of reduction oeis-a228518.R1.H2.R1.H1.R2
-- Credit: @chrisneeley
-- H1 := ∀ n r t u v : ℕ, 1 < r → r < t → 0 < v →     r*u^2 = t*v^2 → t*v^2 ≤ 4*n →     ∀ p q i j : ℕ, p.Prime → q.Prime →       r*n < p^(2^(i+1)) → p^(2^(i+1)) < r*(n+1) →       t*n < q^(2^(j+1)) → q^(2^(j+1)) < t*(n+1) → False

theorem OMA.solution : OMA.R_oeis_a228518_R1_H2_R1_H1_R2.H1 :=
  OMA.R_oeis_a228518_R1_H2_R1_H1_R2.incompatible

