import OMAReductions.R_oeis_a224908_R1_H2_R1_H2_R1_H2_R1

/-!
Idea: the imported parent reduction already proves this finite range as the theorem
`H1_holds` (75 values, composites by small factors, the six primes with witnesses
q = 3, 5, 5, 53, 89, 13 checked by norm_num / kernel). We quote it.
-/

theorem OMA.solution : OMA.R_oeis_a224908_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a224908_R1_H2_R1_H2_R1_H2_R1.H1_holds
