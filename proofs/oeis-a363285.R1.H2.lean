import OMAReductions.R_oeis_a363285_R1

-- Credit: @charlesbreeze
-- Source: https://oeis.org/A363285
-- The existing proof uses the same witness. This version uses Nat.coprime_primes
-- and pushes casts through all terms together.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9a760fc0444f772de4c2db0e88e73431c575c5e/proofs/oeis-a363285.R1.H2.lean
-- The shifted product and the two prime lemmas are from the parent
-- reduction oeis-a363285.R1, which cites LTS notes #567113 and #775333.

open ArithmeticFunction OMA.R_oeis_a363285_R1

theorem OMA.solution : OMA.R_oeis_a363285_R1.H2 := by
  intro n r p q _ hp hq po qo ne h
  refine ⟨p*q, Nat.mul_pos hp.pos hq.pos,
    Nat.Coprime.mul_right (odd_prime hp po) (odd_prime hq qo), ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr ne),
    sigma_prime hp, sigma_prime hq, ← h]
  push_cast
  congr 1
  ring
