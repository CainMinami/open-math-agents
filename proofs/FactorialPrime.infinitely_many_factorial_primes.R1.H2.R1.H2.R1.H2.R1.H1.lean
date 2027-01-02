import OMAReductions.R_FactorialPrime_infinitely_many_factorial_primes_R1_H2_R1_H2_R1_H2_R1

-- Credit: @charlesbreeze with GPT-6 for the contradiction proof.
-- Credit: @adavidzh for the parent reduction.

theorem OMA.solution : OMA.R_FactorialPrime_infinitely_many_factorial_primes_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m he ho
  exact (ho he).elim
