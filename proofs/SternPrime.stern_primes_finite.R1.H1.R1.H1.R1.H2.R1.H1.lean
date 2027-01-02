import OMAReductions.R_SternPrime_stern_primes_finite_R1_H1_R1_H1_R1_H2_R1

open SternPrime

theorem OMA.solution : OMA.R_SternPrime_stern_primes_finite_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro q hlo hhi hst
  have hnone : ∀ r ∈ Finset.Icc 301 600, ¬ IsSternPrime r := by
    decide +kernel
  exact absurd hst (hnone q (Finset.mem_Icc.mpr ⟨by omega, hhi⟩))
