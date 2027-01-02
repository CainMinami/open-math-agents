import OMAReductions.R_mse_3534503_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_mse_3534503_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k m _ hk _ _ h3 _ _ _ h3169 _ _ _ _
  have hd3 : 3 ∣ 2 * k + 1 := Nat.dvd_of_mem_primeFactors h3
  have hd3169 : 3169 ∣ 2 * k + 1 := Nat.dvd_of_mem_primeFactors h3169
  have hcop : Nat.Coprime 3 3169 := by decide
  have hd : 3 * 3169 ∣ 2 * k + 1 := hcop.mul_dvd_of_dvd_of_dvd hd3 hd3169
  have hle : 3 * 3169 ≤ 2 * k + 1 := Nat.le_of_dvd (by omega) hd
  omega
