import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1

-- H1 of the split by walterreade. The contradiction is confined to this branch.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1.H1 := by
  intro S hone _
  refine ⟨0, ?_⟩
  intro n _ _ h
  have hp : Nat.Prime 1 := (Nat.mem_primeFactors.mp (h 1 hone).1).1
  exact (Nat.not_prime_one hp).elim
