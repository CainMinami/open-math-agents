import OMAReductions.R_RepunitPrime_infinitely_many_repunit_primes_R2

/-! The cutoff d*d ≤ m in H1 is exactly d ≤ Nat.sqrt m. -/

theorem OMA.solution : OMA.R_RepunitPrime_infinitely_many_repunit_primes_R2.H1 := by
  intro m hm test
  exact Nat.prime_def_le_sqrt.mpr ⟨hm, fun d hd h => test d hd (Nat.le_sqrt.mp h)⟩
