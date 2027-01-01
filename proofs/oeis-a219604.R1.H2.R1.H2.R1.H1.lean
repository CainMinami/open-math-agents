import OMAReductions.R_oeis_a219604_R1_H2_R1_H2_R1

/-! The imported reduction already proves this finite range as `H1_holds` (75 odd values split
into six blocks, each with explicit primes p, q and n = p + 4 * q, primality checked by
trial division in the kernel). We quote it. -/

theorem OMA.solution : OMA.R_oeis_a219604_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a219604_R1_H2_R1_H2_R1.H1_holds
