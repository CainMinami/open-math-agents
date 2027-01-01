import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1
  intro m k _ hm _ _ _ hc
  exfalso
  have h1 : ∏ p ∈ m.primeFactors, p ∣ m := Nat.prod_primeFactors_dvd m
  have h2 : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd (by omega) h1
  have h3 : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h4 : 2 ^ 54 ≤ 2 ^ m.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hc
  norm_num at h4
  omega
