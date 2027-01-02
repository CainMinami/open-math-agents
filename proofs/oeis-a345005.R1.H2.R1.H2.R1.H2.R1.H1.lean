import OMAReductions.R_oeis_a345005_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a345005_R1_H2_R1_H2_R1_H2_R1.H1 :=
  by intro k hk0 hk1 _ _ e he h12; have hdvd : 3 ^ 12 ∣ k := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr (by omega); have hle : 3 ^ 12 ≤ k := Nat.le_of_dvd (by omega) hdvd; omega
