import OMAReductions.R_oeis_a187714_R1_H1_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a187714_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro u hu hsq
  have hle : 445619399 ≤ u := by omega
  have hgrow : (6 * 445619399 + 3) ^ 2 ≤ (6 * u + 3) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hbig : 7148695169714208807 < (6 * 445619399 + 3) ^ 2 := by decide
  have : 7148695169714208807 < (6 * u + 3) ^ 2 := lt_of_lt_of_le hbig hgrow
  omega
