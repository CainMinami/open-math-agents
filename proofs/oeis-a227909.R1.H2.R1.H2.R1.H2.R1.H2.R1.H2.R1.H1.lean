import OMAReductions.R_oeis_a227909_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
For 3100 < n ≤ 3175 the witness pairs p, q are supplied by the imported
reduction module, which already verifies the primality of p, q and
(p-1)*(q+1)-1 case by case in its theorem `H1_holds`.
-/

theorem OMA.solution :
    OMA.R_oeis_a227909_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a227909_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1_holds
