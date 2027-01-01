import OMAReductions.R_oeis_a047160_R2_H2_R1_H2_R1_H2_R1

/-! The reduction module for this node carries the finite check for the range
10301 < n ≤ 10451 as a proved theorem (`H1_holds`), built from one explicit
witness m per n (n - m and n + m both prime, found by search). So the node's
statement H1 is exactly that theorem. -/
theorem OMA.solution : OMA.R_oeis_a047160_R2_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a047160_R2_H2_R1_H2_R1_H2_R1.H1_holds
