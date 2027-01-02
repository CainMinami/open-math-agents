import OMAReductions.R_wp_are_there_infinitely_many_lucas_primes_R1
import Mathlib

theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_lucas_primes_R1.H1 := by
  refine ⟨8, by decide, by decide, ?_⟩
  have h8 : OMA.S_wp_are_there_infinitely_many_lucas_primes.lucas 8 = 47 := by decide
  rw [h8]
  decide
