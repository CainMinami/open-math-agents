import OMAReductions.R_PierpontPrime_infinitely_many_pierpont_primes_R4_H2_R1_H2_R1

theorem OMA.solution : OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R4_H2_R1_H2_R1.H1 := by
  intro v0 h0 h1
  exact False.elim (h1 h0)
