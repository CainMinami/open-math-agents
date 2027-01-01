import OMAReductions.R_oeis_a025064_R1_H1_R1_H1_R1_H2_R1

/-!
# Proof of oeis-a025064.R1.H1.R1.H1.R1.H2.R1.H1

For `p ≤ 325`, we have `2 * p - 1 ≤ 649 < 1848`, so the hypothesis `1848 < 2 * p - 1`
is vacuous.
-/

theorem OMA.solution : OMA.R_oeis_a025064_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p _ hle _ hgt
  omega
